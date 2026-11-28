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
private def box27686_2_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram102_right.bind (run row27686Orientation.signs 6 0x437575a154a1a471a451a351))).map Grid.toRows)
private def box27686_2_gram130_run0 : Option (Grid 12) := box27686_2_gram130_run0Rows.map Grid.ofRows
private theorem box27686_2_gram130_run0_eq : (box27686_2_gram102_right.bind (run row27686Orientation.signs 6 0x437575a154a1a471a451a351)) = box27686_2_gram130_run0 := by decide +kernel

private theorem box27686_2_gram130_run : box27686_2_gram102_right.bind (run row27686Orientation.signs 6 0x437575a154a1a471a451a351) = box27686_2_gram130_run0 :=
  box27686_2_gram130_run0_eq

private def box27686_2_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram130_run0 0 0 3 7 (-14002409233223) false).map Grid.toRows)
private def box27686_2_gram130_left : Option (Grid 12) := box27686_2_gram130_leftRows.map Grid.ofRows
private theorem box27686_2_gram130_left_eq : splitChild? row27686Orientation.signs box27686_2_gram130_run0 0 0 3 7 (-14002409233223) false = box27686_2_gram130_left := by decide +kernel

private def box27686_2_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram130_run0 0 0 3 7 (-14002409233223) true).map Grid.toRows)
private def box27686_2_gram130_right : Option (Grid 12) := box27686_2_gram130_rightRows.map Grid.ofRows
private theorem box27686_2_gram130_right_eq : splitChild? row27686Orientation.signs box27686_2_gram130_run0 0 0 3 7 (-14002409233223) true = box27686_2_gram130_right := by decide +kernel

private def box27686_2_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram130_left.bind (run row27686Orientation.signs 8 0x97409741a931403187a3914343717031))).map Grid.toRows)
private def box27686_2_gram131_run0 : Option (Grid 12) := box27686_2_gram131_run0Rows.map Grid.ofRows
private theorem box27686_2_gram131_run0_eq : (box27686_2_gram130_left.bind (run row27686Orientation.signs 8 0x97409741a931403187a3914343717031)) = box27686_2_gram131_run0 := by decide +kernel

private theorem box27686_2_gram131_run : box27686_2_gram130_left.bind (run row27686Orientation.signs 8 0x97409741a931403187a3914343717031) = box27686_2_gram131_run0 :=
  box27686_2_gram131_run0_eq

private def box27686_2_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram131_run0 0 0 1 7 (-133219048460435) false).map Grid.toRows)
private def box27686_2_gram131_left : Option (Grid 12) := box27686_2_gram131_leftRows.map Grid.ofRows
private theorem box27686_2_gram131_left_eq : splitChild? row27686Orientation.signs box27686_2_gram131_run0 0 0 1 7 (-133219048460435) false = box27686_2_gram131_left := by decide +kernel

private def box27686_2_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram131_run0 0 0 1 7 (-133219048460435) true).map Grid.toRows)
private def box27686_2_gram131_right : Option (Grid 12) := box27686_2_gram131_rightRows.map Grid.ofRows
private theorem box27686_2_gram131_right_eq : splitChild? row27686Orientation.signs box27686_2_gram131_run0 0 0 1 7 (-133219048460435) true = box27686_2_gram131_right := by decide +kernel

private def box27686_2_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram131_left.bind (run row27686Orientation.signs 18 0x91738091974087938493917390739871a0414031a9409740a07350739143a47143717031))).map Grid.toRows)
private def box27686_2_gram132_run0 : Option (Grid 12) := box27686_2_gram132_run0Rows.map Grid.ofRows
private theorem box27686_2_gram132_run0_eq : (box27686_2_gram131_left.bind (run row27686Orientation.signs 18 0x91738091974087938493917390739871a0414031a9409740a07350739143a47143717031)) = box27686_2_gram132_run0 := by decide +kernel

private theorem box27686_2_gram132_run : box27686_2_gram131_left.bind (run row27686Orientation.signs 18 0x91738091974087938493917390739871a0414031a9409740a07350739143a47143717031) = box27686_2_gram132_run0 :=
  box27686_2_gram132_run0_eq

private def box27686_2_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram132_run0 0 0 1 10 (180634374152753) false).map Grid.toRows)
private def box27686_2_gram132_left : Option (Grid 12) := box27686_2_gram132_leftRows.map Grid.ofRows
private theorem box27686_2_gram132_left_eq : splitChild? row27686Orientation.signs box27686_2_gram132_run0 0 0 1 10 (180634374152753) false = box27686_2_gram132_left := by decide +kernel

private def box27686_2_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram132_run0 0 0 1 10 (180634374152753) true).map Grid.toRows)
private def box27686_2_gram132_right : Option (Grid 12) := box27686_2_gram132_rightRows.map Grid.ofRows
private theorem box27686_2_gram132_right_eq : splitChild? row27686Orientation.signs box27686_2_gram132_run0 0 0 1 10 (180634374152753) true = box27686_2_gram132_right := by decide +kernel

private def box27686_2_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram132_left.bind (run row27686Orientation.signs 28 0xb783b7535371b3a973a9a9b8b7a88793ba81a9409740b198b19390839873b39887a380a39873a341a041984084a780a375a1a471a451a051))).map Grid.toRows)
private def box27686_2_gram133_run0 : Option (Grid 12) := box27686_2_gram133_run0Rows.map Grid.ofRows
private theorem box27686_2_gram133_run0_eq : (box27686_2_gram132_left.bind (run row27686Orientation.signs 28 0xb783b7535371b3a973a9a9b8b7a88793ba81a9409740b198b19390839873b39887a380a39873a341a041984084a780a375a1a471a451a051)) = box27686_2_gram133_run0 := by decide +kernel

private theorem box27686_2_gram133_run : box27686_2_gram132_left.bind (run row27686Orientation.signs 28 0xb783b7535371b3a973a9a9b8b7a88793ba81a9409740b198b19390839873b39887a380a39873a341a041984084a780a375a1a471a451a051) = box27686_2_gram133_run0 :=
  box27686_2_gram133_run0_eq

def box27686_2_gram133 : Tree 12 := .close 28 0xb783b7535371b3a973a9a9b8b7a88793ba81a9409740b198b19390839873b39887a380a39873a341a041984084a780a375a1a471a451a051
private theorem box27686_2_gram133_checked : box27686_2_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram132_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram133_run (by decide +kernel)

private def box27686_2_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram132_right.bind (run row27686Orientation.signs 32 0xb753b781b3a9b7a8b398b198b194917497a381a3a983a9739873ba81a34198409740914084a74375b1949174705497a387a375a381a3a983507375a154a1a471a451a351))).map Grid.toRows)
private def box27686_2_gram134_run0 : Option (Grid 12) := box27686_2_gram134_run0Rows.map Grid.ofRows
private theorem box27686_2_gram134_run0_eq : (box27686_2_gram132_right.bind (run row27686Orientation.signs 32 0xb753b781b3a9b7a8b398b198b194917497a381a3a983a9739873ba81a34198409740914084a74375b1949174705497a387a375a381a3a983507375a154a1a471a451a351)) = box27686_2_gram134_run0 := by decide +kernel

private def box27686_2_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram134_run0.bind (run row27686Orientation.signs 2 0xb753b781))).map Grid.toRows)
private def box27686_2_gram134_run32 : Option (Grid 12) := box27686_2_gram134_run32Rows.map Grid.ofRows
private theorem box27686_2_gram134_run32_eq : (box27686_2_gram134_run0.bind (run row27686Orientation.signs 2 0xb753b781)) = box27686_2_gram134_run32 := by decide +kernel

private theorem box27686_2_gram134_run : box27686_2_gram132_right.bind (run row27686Orientation.signs 34 0xb753b781b3a9b7a8b398b198b194917497a381a3a983a9739873ba81a34198409740914084a74375b1949174705497a387a375a381a3a983507375a154a1a471a451a351) = box27686_2_gram134_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb753b781b3a9b7a8b398b198b194917497a381a3a983a9739873ba81a34198409740914084a74375b1949174705497a387a375a381a3a983507375a154a1a471a451a351 box27686_2_gram134_run0_eq (box27686_2_gram134_run32_eq)

def box27686_2_gram134 : Tree 12 := .close 34 0xb753b781b3a9b7a8b398b198b194917497a381a3a983a9739873ba81a34198409740914084a74375b1949174705497a387a375a381a3a983507375a154a1a471a451a351
private theorem box27686_2_gram134_checked : box27686_2_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram132_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram134_run (by decide +kernel)

def box27686_2_gram132 : Tree 12 := .split 18 0x91738091974087938493917390739871a0414031a9409740a07350739143a47143717031 1 10 (180634374152753) box27686_2_gram133 box27686_2_gram134
private theorem box27686_2_gram132_checked : box27686_2_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram131_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram132_run box27686_2_gram132_left_eq box27686_2_gram132_right_eq box27686_2_gram133_checked box27686_2_gram134_checked

private def box27686_2_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram131_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7533270b397b7a8ba81b1988793b1939173b39898739840974080a38493809198718471a0417031403187a375a38793849391439871a471a37143717341))).map Grid.toRows)
private def box27686_2_gram135_run0 : Option (Grid 12) := box27686_2_gram135_run0Rows.map Grid.ofRows
private theorem box27686_2_gram135_run0_eq : (box27686_2_gram131_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7533270b397b7a8ba81b1988793b1939173b39898739840974080a38493809198718471a0417031403187a375a38793849391439871a471a37143717341)) = box27686_2_gram135_run0 := by decide +kernel

private def box27686_2_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram135_run0.bind (run row27686Orientation.signs 4 0x52b6b265b573b273))).map Grid.toRows)
private def box27686_2_gram135_run32 : Option (Grid 12) := box27686_2_gram135_run32Rows.map Grid.ofRows
private theorem box27686_2_gram135_run32_eq : (box27686_2_gram135_run0.bind (run row27686Orientation.signs 4 0x52b6b265b573b273)) = box27686_2_gram135_run32 := by decide +kernel

private theorem box27686_2_gram135_run : box27686_2_gram131_right.bind (run row27686Orientation.signs 36 0x52b6b265b573b2735273b7533270b397b7a8ba81b1988793b1939173b39898739840974080a38493809198718471a0417031403187a375a38793849391439871a471a37143717341) = box27686_2_gram135_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b265b573b2735273b7533270b397b7a8ba81b1988793b1939173b39898739840974080a38493809198718471a0417031403187a375a38793849391439871a471a37143717341 box27686_2_gram135_run0_eq (box27686_2_gram135_run32_eq)

def box27686_2_gram135 : Tree 12 := .close 36 0x52b6b265b573b2735273b7533270b397b7a8ba81b1988793b1939173b39898739840974080a38493809198718471a0417031403187a375a38793849391439871a471a37143717341
private theorem box27686_2_gram135_checked : box27686_2_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram131_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram135_run (by decide +kernel)

def box27686_2_gram131 : Tree 12 := .split 8 0x97409741a931403187a3914343717031 1 7 (-133219048460435) box27686_2_gram132 box27686_2_gram135
private theorem box27686_2_gram131_checked : box27686_2_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram130_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram131_run box27686_2_gram131_left_eq box27686_2_gram131_right_eq box27686_2_gram132_checked box27686_2_gram135_checked

private def box27686_2_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram130_right.bind (run row27686Orientation.signs 8 0xa953954095415073547187a375a37031))).map Grid.toRows)
private def box27686_2_gram136_run0 : Option (Grid 12) := box27686_2_gram136_run0Rows.map Grid.ofRows
private theorem box27686_2_gram136_run0_eq : (box27686_2_gram130_right.bind (run row27686Orientation.signs 8 0xa953954095415073547187a375a37031)) = box27686_2_gram136_run0 := by decide +kernel

private theorem box27686_2_gram136_run : box27686_2_gram130_right.bind (run row27686Orientation.signs 8 0xa953954095415073547187a375a37031) = box27686_2_gram136_run0 :=
  box27686_2_gram136_run0_eq

private def box27686_2_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram136_run0 0 0 1 7 (-133219048460435) false).map Grid.toRows)
private def box27686_2_gram136_left : Option (Grid 12) := box27686_2_gram136_leftRows.map Grid.ofRows
private theorem box27686_2_gram136_left_eq : splitChild? row27686Orientation.signs box27686_2_gram136_run0 0 0 1 7 (-133219048460435) false = box27686_2_gram136_left := by decide +kernel

private def box27686_2_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram136_run0 0 0 1 7 (-133219048460435) true).map Grid.toRows)
private def box27686_2_gram136_right : Option (Grid 12) := box27686_2_gram136_rightRows.map Grid.ofRows
private theorem box27686_2_gram136_right_eq : splitChild? row27686Orientation.signs box27686_2_gram136_run0 0 0 1 7 (-133219048460435) true = box27686_2_gram136_right := by decide +kernel

private def box27686_2_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram136_left.bind (run row27686Orientation.signs 32 0xb397b387b753b781b3a9a9b8b7a8b573ba81b198b193b375b783a9739873b5739173b7a8b39887a375a387939873a3519840974084a770548793547153714031984084a7437587a375a3879384939073a3519870a9409740a07380735073a471547153714371974175317031))).map Grid.toRows)
private def box27686_2_gram137_run0 : Option (Grid 12) := box27686_2_gram137_run0Rows.map Grid.ofRows
private theorem box27686_2_gram137_run0_eq : (box27686_2_gram136_left.bind (run row27686Orientation.signs 32 0xb397b387b753b781b3a9a9b8b7a8b573ba81b198b193b375b783a9739873b5739173b7a8b39887a375a387939873a3519840974084a770548793547153714031984084a7437587a375a3879384939073a3519870a9409740a07380735073a471547153714371974175317031)) = box27686_2_gram137_run0 := by decide +kernel

private def box27686_2_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram137_run0.bind (run row27686Orientation.signs 22 0xb397b387b753b781b3a9a9b8b7a8b573ba81b198b193b375b783a9739873b5739173b7a8b39887a375a38793))).map Grid.toRows)
private def box27686_2_gram137_run32 : Option (Grid 12) := box27686_2_gram137_run32Rows.map Grid.ofRows
private theorem box27686_2_gram137_run32_eq : (box27686_2_gram137_run0.bind (run row27686Orientation.signs 22 0xb397b387b753b781b3a9a9b8b7a8b573ba81b198b193b375b783a9739873b5739173b7a8b39887a375a38793)) = box27686_2_gram137_run32 := by decide +kernel

private theorem box27686_2_gram137_run : box27686_2_gram136_left.bind (run row27686Orientation.signs 54 0xb397b387b753b781b3a9a9b8b7a8b573ba81b198b193b375b783a9739873b5739173b7a8b39887a375a387939873a3519840974084a770548793547153714031984084a7437587a375a3879384939073a3519870a9409740a07380735073a471547153714371974175317031) = box27686_2_gram137_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xb397b387b753b781b3a9a9b8b7a8b573ba81b198b193b375b783a9739873b5739173b7a8b39887a375a387939873a3519840974084a770548793547153714031984084a7437587a375a3879384939073a3519870a9409740a07380735073a471547153714371974175317031 box27686_2_gram137_run0_eq (box27686_2_gram137_run32_eq)

def box27686_2_gram137 : Tree 12 := .close 54 0xb397b387b753b781b3a9a9b8b7a8b573ba81b198b193b375b783a9739873b5739173b7a8b39887a375a387939873a3519840974084a770548793547153714031984084a7437587a375a3879384939073a3519870a9409740a07380735073a471547153714371974175317031
private theorem box27686_2_gram137_checked : box27686_2_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram136_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram137_run (by decide +kernel)

private def box27686_2_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram136_right.bind (run row27686Orientation.signs 10 0x8793849398714031327097409143437197417031))).map Grid.toRows)
private def box27686_2_gram138_run0 : Option (Grid 12) := box27686_2_gram138_run0Rows.map Grid.ofRows
private theorem box27686_2_gram138_run0_eq : (box27686_2_gram136_right.bind (run row27686Orientation.signs 10 0x8793849398714031327097409143437197417031)) = box27686_2_gram138_run0 := by decide +kernel

private theorem box27686_2_gram138_run : box27686_2_gram136_right.bind (run row27686Orientation.signs 10 0x8793849398714031327097409143437197417031) = box27686_2_gram138_run0 :=
  box27686_2_gram138_run0_eq

private def box27686_2_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram138_run0 0 0 1 10 (180634374152753) false).map Grid.toRows)
private def box27686_2_gram138_left : Option (Grid 12) := box27686_2_gram138_leftRows.map Grid.ofRows
private theorem box27686_2_gram138_left_eq : splitChild? row27686Orientation.signs box27686_2_gram138_run0 0 0 1 10 (180634374152753) false = box27686_2_gram138_left := by decide +kernel

private def box27686_2_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram138_run0 0 0 1 10 (180634374152753) true).map Grid.toRows)
private def box27686_2_gram138_right : Option (Grid 12) := box27686_2_gram138_rightRows.map Grid.ofRows
private theorem box27686_2_gram138_right_eq : splitChild? row27686Orientation.signs box27686_2_gram138_run0 0 0 1 10 (180634374152753) true = box27686_2_gram138_right := by decide +kernel

private def box27686_2_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram138_left.bind (run row27686Orientation.signs 12 0x9840847180a38793a341a041984084a780a375a1a471a051))).map Grid.toRows)
private def box27686_2_gram139_run0 : Option (Grid 12) := box27686_2_gram139_run0Rows.map Grid.ofRows
private theorem box27686_2_gram139_run0_eq : (box27686_2_gram138_left.bind (run row27686Orientation.signs 12 0x9840847180a38793a341a041984084a780a375a1a471a051)) = box27686_2_gram139_run0 := by decide +kernel

private theorem box27686_2_gram139_run : box27686_2_gram138_left.bind (run row27686Orientation.signs 12 0x9840847180a38793a341a041984084a780a375a1a471a051) = box27686_2_gram139_run0 :=
  box27686_2_gram139_run0_eq

private def box27686_2_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram139_run0 0 0 3 7 (-1872162220327) false).map Grid.toRows)
private def box27686_2_gram139_left : Option (Grid 12) := box27686_2_gram139_leftRows.map Grid.ofRows
private theorem box27686_2_gram139_left_eq : splitChild? row27686Orientation.signs box27686_2_gram139_run0 0 0 3 7 (-1872162220327) false = box27686_2_gram139_left := by decide +kernel

private def box27686_2_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram139_run0 0 0 3 7 (-1872162220327) true).map Grid.toRows)
private def box27686_2_gram139_right : Option (Grid 12) := box27686_2_gram139_rightRows.map Grid.ofRows
private theorem box27686_2_gram139_right_eq : splitChild? row27686Orientation.signs box27686_2_gram139_run0 0 0 3 7 (-1872162220327) true = box27686_2_gram139_right := by decide +kernel

private def box27686_2_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram139_left.bind (run row27686Orientation.signs 18 0x52b6b265b573b273b7a8ba81b781b1988793b193b3989873527391733270974087a37031))).map Grid.toRows)
private def box27686_2_gram140_run0 : Option (Grid 12) := box27686_2_gram140_run0Rows.map Grid.ofRows
private theorem box27686_2_gram140_run0_eq : (box27686_2_gram139_left.bind (run row27686Orientation.signs 18 0x52b6b265b573b273b7a8ba81b781b1988793b193b3989873527391733270974087a37031)) = box27686_2_gram140_run0 := by decide +kernel

private theorem box27686_2_gram140_run : box27686_2_gram139_left.bind (run row27686Orientation.signs 18 0x52b6b265b573b273b7a8ba81b781b1988793b193b3989873527391733270974087a37031) = box27686_2_gram140_run0 :=
  box27686_2_gram140_run0_eq

def box27686_2_gram140 : Tree 12 := .close 18 0x52b6b265b573b273b7a8ba81b781b1988793b193b3989873527391733270974087a37031
private theorem box27686_2_gram140_checked : box27686_2_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram139_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram140_run (by decide +kernel)

private def box27686_2_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram139_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b39752b6b573b273b7a8ba81b198b1939873917381739740b398b375b7839873b57390739740b7a8b3988793b7839783987390733270974087a3879390737031))).map Grid.toRows)
private def box27686_2_gram141_run0 : Option (Grid 12) := box27686_2_gram141_run0Rows.map Grid.ofRows
private theorem box27686_2_gram141_run0_eq : (box27686_2_gram139_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b39752b6b573b273b7a8ba81b198b1939873917381739740b398b375b7839873b57390739740b7a8b3988793b7839783987390733270974087a3879390737031)) = box27686_2_gram141_run0 := by decide +kernel

private def box27686_2_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram141_run0.bind (run row27686Orientation.signs 5 0xb265b573b2735273b753))).map Grid.toRows)
private def box27686_2_gram141_run32 : Option (Grid 12) := box27686_2_gram141_run32Rows.map Grid.ofRows
private theorem box27686_2_gram141_run32_eq : (box27686_2_gram141_run0.bind (run row27686Orientation.signs 5 0xb265b573b2735273b753)) = box27686_2_gram141_run32 := by decide +kernel

private theorem box27686_2_gram141_run : box27686_2_gram139_right.bind (run row27686Orientation.signs 37 0xb265b573b2735273b753b39752b6b573b273b7a8ba81b198b1939873917381739740b398b375b7839873b57390739740b7a8b3988793b7839783987390733270974087a3879390737031) = box27686_2_gram141_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb265b573b2735273b753b39752b6b573b273b7a8ba81b198b1939873917381739740b398b375b7839873b57390739740b7a8b3988793b7839783987390733270974087a3879390737031 box27686_2_gram141_run0_eq (box27686_2_gram141_run32_eq)

def box27686_2_gram141 : Tree 12 := .close 37 0xb265b573b2735273b753b39752b6b573b273b7a8ba81b198b1939873917381739740b398b375b7839873b57390739740b7a8b3988793b7839783987390733270974087a3879390737031
private theorem box27686_2_gram141_checked : box27686_2_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram139_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram141_run (by decide +kernel)

def box27686_2_gram139 : Tree 12 := .split 12 0x9840847180a38793a341a041984084a780a375a1a471a051 3 7 (-1872162220327) box27686_2_gram140 box27686_2_gram141
private theorem box27686_2_gram139_checked : box27686_2_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram138_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram139_run box27686_2_gram139_left_eq box27686_2_gram139_right_eq box27686_2_gram140_checked box27686_2_gram141_checked

private def box27686_2_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram138_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273ba81b7815371874132a0b7a8b398b198b375917497a387a375a381a371a3b193a983b783a273ba81a3518741a03132a09840b7a8b37590a380a38493b193ba83b783a973a273917387a184715371a351a031403132a09740b3984375b79497a387a375a381a371a3a9839873a273a38154715371a03170319840974084a787a375a381a371a380a380a1a471a351a051a031))).map Grid.toRows)
private def box27686_2_gram142_run0 : Option (Grid 12) := box27686_2_gram142_run0Rows.map Grid.ofRows
private theorem box27686_2_gram142_run0_eq : (box27686_2_gram138_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273ba81b7815371874132a0b7a8b398b198b375917497a387a375a381a371a3b193a983b783a273ba81a3518741a03132a09840b7a8b37590a380a38493b193ba83b783a973a273917387a184715371a351a031403132a09740b3984375b79497a387a375a381a371a3a9839873a273a38154715371a03170319840974084a787a375a381a371a380a380a1a471a351a051a031)) = box27686_2_gram142_run0 := by decide +kernel

private def box27686_2_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram142_run0.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273ba81b7815371874132a0b7a8b398b198b375917497a387a375a381a371a3b193a983b783a273ba81a3518741a03132a09840b7a8b37590a380a38493b193ba83b783a973a273917387a184715371a351a031))).map Grid.toRows)
private def box27686_2_gram142_run32 : Option (Grid 12) := box27686_2_gram142_run32Rows.map Grid.ofRows
private theorem box27686_2_gram142_run32_eq : (box27686_2_gram142_run0.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a2735273ba81b7815371874132a0b7a8b398b198b375917497a387a375a381a371a3b193a983b783a273ba81a3518741a03132a09840b7a8b37590a380a38493b193ba83b783a973a273917387a184715371a351a031)) = box27686_2_gram142_run32 := by decide +kernel

private def box27686_2_gram142_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram142_run32.bind (run row27686Orientation.signs 15 0x52b6b265b2a3b573a2735273ba81b7815371874132a0b7a8b398b198b375))).map Grid.toRows)
private def box27686_2_gram142_run64 : Option (Grid 12) := box27686_2_gram142_run64Rows.map Grid.ofRows
private theorem box27686_2_gram142_run64_eq : (box27686_2_gram142_run32.bind (run row27686Orientation.signs 15 0x52b6b265b2a3b573a2735273ba81b7815371874132a0b7a8b398b198b375)) = box27686_2_gram142_run64 := by decide +kernel

private theorem box27686_2_gram142_run : box27686_2_gram138_right.bind (run row27686Orientation.signs 79 0x52b6b265b2a3b573a2735273ba81b7815371874132a0b7a8b398b198b375917497a387a375a381a371a3b193a983b783a273ba81a3518741a03132a09840b7a8b37590a380a38493b193ba83b783a973a273917387a184715371a351a031403132a09740b3984375b79497a387a375a381a371a3a9839873a273a38154715371a03170319840974084a787a375a381a371a380a380a1a471a351a051a031) = box27686_2_gram142_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x52b6b265b2a3b573a2735273ba81b7815371874132a0b7a8b398b198b375917497a387a375a381a371a3b193a983b783a273ba81a3518741a03132a09840b7a8b37590a380a38493b193ba83b783a973a273917387a184715371a351a031403132a09740b3984375b79497a387a375a381a371a3a9839873a273a38154715371a03170319840974084a787a375a381a371a380a380a1a471a351a051a031 box27686_2_gram142_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x52b6b265b2a3b573a2735273ba81b7815371874132a0b7a8b398b198b375917497a387a375a381a371a3b193a983b783a273ba81a3518741a03132a09840b7a8b37590a380a38493b193ba83b783a973a273917387a184715371a351a031 box27686_2_gram142_run32_eq (box27686_2_gram142_run64_eq))

def box27686_2_gram142 : Tree 12 := .close 79 0x52b6b265b2a3b573a2735273ba81b7815371874132a0b7a8b398b198b375917497a387a375a381a371a3b193a983b783a273ba81a3518741a03132a09840b7a8b37590a380a38493b193ba83b783a973a273917387a184715371a351a031403132a09740b3984375b79497a387a375a381a371a3a9839873a273a38154715371a03170319840974084a787a375a381a371a380a380a1a471a351a051a031
private theorem box27686_2_gram142_checked : box27686_2_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram138_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram142_run (by decide +kernel)

def box27686_2_gram138 : Tree 12 := .split 10 0x8793849398714031327097409143437197417031 1 10 (180634374152753) box27686_2_gram139 box27686_2_gram142
private theorem box27686_2_gram138_checked : box27686_2_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram136_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram138_run box27686_2_gram138_left_eq box27686_2_gram138_right_eq box27686_2_gram139_checked box27686_2_gram142_checked

def box27686_2_gram136 : Tree 12 := .split 8 0xa953954095415073547187a375a37031 1 7 (-133219048460435) box27686_2_gram137 box27686_2_gram138
private theorem box27686_2_gram136_checked : box27686_2_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram130_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram136_run box27686_2_gram136_left_eq box27686_2_gram136_right_eq box27686_2_gram137_checked box27686_2_gram138_checked

def box27686_2_gram130 : Tree 12 := .split 6 0x437575a154a1a471a451a351 3 7 (-14002409233223) box27686_2_gram131 box27686_2_gram136
theorem box27686_2_gram130_checked : box27686_2_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram102_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram130_run box27686_2_gram130_left_eq box27686_2_gram130_right_eq box27686_2_gram131_checked box27686_2_gram136_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
