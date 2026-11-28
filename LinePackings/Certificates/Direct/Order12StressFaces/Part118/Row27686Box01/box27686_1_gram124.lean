module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram96_right.bind (run row27686Orientation.signs 6 0x437575a154a1a471a451a351))).map Grid.toRows)
private def box27686_1_gram124_run0 : Option (Grid 12) := box27686_1_gram124_run0Rows.map Grid.ofRows
private theorem box27686_1_gram124_run0_eq : (box27686_1_gram96_right.bind (run row27686Orientation.signs 6 0x437575a154a1a471a451a351)) = box27686_1_gram124_run0 := by decide +kernel

private theorem box27686_1_gram124_run : box27686_1_gram96_right.bind (run row27686Orientation.signs 6 0x437575a154a1a471a451a351) = box27686_1_gram124_run0 :=
  box27686_1_gram124_run0_eq

private def box27686_1_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram124_run0 0 0 3 7 (-14426060611487) false).map Grid.toRows)
private def box27686_1_gram124_left : Option (Grid 12) := box27686_1_gram124_leftRows.map Grid.ofRows
private theorem box27686_1_gram124_left_eq : splitChild? row27686Orientation.signs box27686_1_gram124_run0 0 0 3 7 (-14426060611487) false = box27686_1_gram124_left := by decide +kernel

private def box27686_1_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram124_run0 0 0 3 7 (-14426060611487) true).map Grid.toRows)
private def box27686_1_gram124_right : Option (Grid 12) := box27686_1_gram124_rightRows.map Grid.ofRows
private theorem box27686_1_gram124_right_eq : splitChild? row27686Orientation.signs box27686_1_gram124_run0 0 0 3 7 (-14426060611487) true = box27686_1_gram124_right := by decide +kernel

private def box27686_1_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram124_left.bind (run row27686Orientation.signs 7 0x97409741a93187a3914343717031))).map Grid.toRows)
private def box27686_1_gram125_run0 : Option (Grid 12) := box27686_1_gram125_run0Rows.map Grid.ofRows
private theorem box27686_1_gram125_run0_eq : (box27686_1_gram124_left.bind (run row27686Orientation.signs 7 0x97409741a93187a3914343717031)) = box27686_1_gram125_run0 := by decide +kernel

private theorem box27686_1_gram125_run : box27686_1_gram124_left.bind (run row27686Orientation.signs 7 0x97409741a93187a3914343717031) = box27686_1_gram125_run0 :=
  box27686_1_gram125_run0_eq

private def box27686_1_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram125_run0 0 0 1 7 (-132902723294452) false).map Grid.toRows)
private def box27686_1_gram125_left : Option (Grid 12) := box27686_1_gram125_leftRows.map Grid.ofRows
private theorem box27686_1_gram125_left_eq : splitChild? row27686Orientation.signs box27686_1_gram125_run0 0 0 1 7 (-132902723294452) false = box27686_1_gram125_left := by decide +kernel

private def box27686_1_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram125_run0 0 0 1 7 (-132902723294452) true).map Grid.toRows)
private def box27686_1_gram125_right : Option (Grid 12) := box27686_1_gram125_rightRows.map Grid.ofRows
private theorem box27686_1_gram125_right_eq : splitChild? row27686Orientation.signs box27686_1_gram125_run0 0 0 1 7 (-132902723294452) true = box27686_1_gram125_right := by decide +kernel

private def box27686_1_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram125_left.bind (run row27686Orientation.signs 15 0x80918793849391739871a0414031a9409740a07350739143a47143717031))).map Grid.toRows)
private def box27686_1_gram126_run0 : Option (Grid 12) := box27686_1_gram126_run0Rows.map Grid.ofRows
private theorem box27686_1_gram126_run0_eq : (box27686_1_gram125_left.bind (run row27686Orientation.signs 15 0x80918793849391739871a0414031a9409740a07350739143a47143717031)) = box27686_1_gram126_run0 := by decide +kernel

private theorem box27686_1_gram126_run : box27686_1_gram125_left.bind (run row27686Orientation.signs 15 0x80918793849391739871a0414031a9409740a07350739143a47143717031) = box27686_1_gram126_run0 :=
  box27686_1_gram126_run0_eq

private def box27686_1_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram126_run0 0 0 1 10 (180405787128448) false).map Grid.toRows)
private def box27686_1_gram126_left : Option (Grid 12) := box27686_1_gram126_leftRows.map Grid.ofRows
private theorem box27686_1_gram126_left_eq : splitChild? row27686Orientation.signs box27686_1_gram126_run0 0 0 1 10 (180405787128448) false = box27686_1_gram126_left := by decide +kernel

private def box27686_1_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram126_run0 0 0 1 10 (180405787128448) true).map Grid.toRows)
private def box27686_1_gram126_right : Option (Grid 12) := box27686_1_gram126_rightRows.map Grid.ofRows
private theorem box27686_1_gram126_right_eq : splitChild? row27686Orientation.signs box27686_1_gram126_run0 0 0 1 10 (180405787128448) true = box27686_1_gram126_right := by decide +kernel

private def box27686_1_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram126_left.bind (run row27686Orientation.signs 25 0xb783b75375a1b3a973a9a9b8b7a88793ba81a9409740b198b1939083b39880a39873a041984084a787a380a3a471a051a341))).map Grid.toRows)
private def box27686_1_gram127_run0 : Option (Grid 12) := box27686_1_gram127_run0Rows.map Grid.ofRows
private theorem box27686_1_gram127_run0_eq : (box27686_1_gram126_left.bind (run row27686Orientation.signs 25 0xb783b75375a1b3a973a9a9b8b7a88793ba81a9409740b198b1939083b39880a39873a041984084a787a380a3a471a051a341)) = box27686_1_gram127_run0 := by decide +kernel

private theorem box27686_1_gram127_run : box27686_1_gram126_left.bind (run row27686Orientation.signs 25 0xb783b75375a1b3a973a9a9b8b7a88793ba81a9409740b198b1939083b39880a39873a041984084a787a380a3a471a051a341) = box27686_1_gram127_run0 :=
  box27686_1_gram127_run0_eq

def box27686_1_gram127 : Tree 12 := .close 25 0xb783b75375a1b3a973a9a9b8b7a88793ba81a9409740b198b1939083b39880a39873a041984084a787a380a3a471a051a341
private theorem box27686_1_gram127_checked : box27686_1_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram126_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram127_run (by decide +kernel)

private def box27686_1_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram126_right.bind (run row27686Orientation.signs 32 0xb753b781b3a9b7a8b398b198b194917497a38793a983a9739873ba81a341974091404375b1949174705498a397a387a375a381a390a3a983a97354a1a451a351a051a031))).map Grid.toRows)
private def box27686_1_gram128_run0 : Option (Grid 12) := box27686_1_gram128_run0Rows.map Grid.ofRows
private theorem box27686_1_gram128_run0_eq : (box27686_1_gram126_right.bind (run row27686Orientation.signs 32 0xb753b781b3a9b7a8b398b198b194917497a38793a983a9739873ba81a341974091404375b1949174705498a397a387a375a381a390a3a983a97354a1a451a351a051a031)) = box27686_1_gram128_run0 := by decide +kernel

private def box27686_1_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram128_run0.bind (run row27686Orientation.signs 2 0xb753b781))).map Grid.toRows)
private def box27686_1_gram128_run32 : Option (Grid 12) := box27686_1_gram128_run32Rows.map Grid.ofRows
private theorem box27686_1_gram128_run32_eq : (box27686_1_gram128_run0.bind (run row27686Orientation.signs 2 0xb753b781)) = box27686_1_gram128_run32 := by decide +kernel

private theorem box27686_1_gram128_run : box27686_1_gram126_right.bind (run row27686Orientation.signs 34 0xb753b781b3a9b7a8b398b198b194917497a38793a983a9739873ba81a341974091404375b1949174705498a397a387a375a381a390a3a983a97354a1a451a351a051a031) = box27686_1_gram128_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb753b781b3a9b7a8b398b198b194917497a38793a983a9739873ba81a341974091404375b1949174705498a397a387a375a381a390a3a983a97354a1a451a351a051a031 box27686_1_gram128_run0_eq (box27686_1_gram128_run32_eq)

def box27686_1_gram128 : Tree 12 := .close 34 0xb753b781b3a9b7a8b398b198b194917497a38793a983a9739873ba81a341974091404375b1949174705498a397a387a375a381a390a3a983a97354a1a451a351a051a031
private theorem box27686_1_gram128_checked : box27686_1_gram128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram126_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram128_run (by decide +kernel)

def box27686_1_gram126 : Tree 12 := .split 15 0x80918793849391739871a0414031a9409740a07350739143a47143717031 1 10 (180405787128448) box27686_1_gram127 box27686_1_gram128
private theorem box27686_1_gram126_checked : box27686_1_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram125_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram126_run box27686_1_gram126_left_eq box27686_1_gram126_right_eq box27686_1_gram127_checked box27686_1_gram128_checked

private def box27686_1_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram125_right.bind (run row27686Orientation.signs 32 0x53a253723270a39752b6b265709497a3b573b273a273b3a9a9b8b7a8ba81b781b1988793b193b398a97398735273917332709840974080a3849398718471a04170314031a940974087a375a387938493a0739871a471a371437173417031))).map Grid.toRows)
private def box27686_1_gram129_run0 : Option (Grid 12) := box27686_1_gram129_run0Rows.map Grid.ofRows
private theorem box27686_1_gram129_run0_eq : (box27686_1_gram125_right.bind (run row27686Orientation.signs 32 0x53a253723270a39752b6b265709497a3b573b273a273b3a9a9b8b7a8ba81b781b1988793b193b398a97398735273917332709840974080a3849398718471a04170314031a940974087a375a387938493a0739871a471a371437173417031)) = box27686_1_gram129_run0 := by decide +kernel

private def box27686_1_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram129_run0.bind (run row27686Orientation.signs 15 0x53a253723270a39752b6b265709497a3b573b273a273b3a9a9b8b7a8ba81))).map Grid.toRows)
private def box27686_1_gram129_run32 : Option (Grid 12) := box27686_1_gram129_run32Rows.map Grid.ofRows
private theorem box27686_1_gram129_run32_eq : (box27686_1_gram129_run0.bind (run row27686Orientation.signs 15 0x53a253723270a39752b6b265709497a3b573b273a273b3a9a9b8b7a8ba81)) = box27686_1_gram129_run32 := by decide +kernel

private theorem box27686_1_gram129_run : box27686_1_gram125_right.bind (run row27686Orientation.signs 47 0x53a253723270a39752b6b265709497a3b573b273a273b3a9a9b8b7a8ba81b781b1988793b193b398a97398735273917332709840974080a3849398718471a04170314031a940974087a375a387938493a0739871a471a371437173417031) = box27686_1_gram129_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x53a253723270a39752b6b265709497a3b573b273a273b3a9a9b8b7a8ba81b781b1988793b193b398a97398735273917332709840974080a3849398718471a04170314031a940974087a375a387938493a0739871a471a371437173417031 box27686_1_gram129_run0_eq (box27686_1_gram129_run32_eq)

def box27686_1_gram129 : Tree 12 := .close 47 0x53a253723270a39752b6b265709497a3b573b273a273b3a9a9b8b7a8ba81b781b1988793b193b398a97398735273917332709840974080a3849398718471a04170314031a940974087a375a387938493a0739871a471a371437173417031
private theorem box27686_1_gram129_checked : box27686_1_gram129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram125_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram129_run (by decide +kernel)

def box27686_1_gram125 : Tree 12 := .split 7 0x97409741a93187a3914343717031 1 7 (-132902723294452) box27686_1_gram126 box27686_1_gram129
private theorem box27686_1_gram125_checked : box27686_1_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram124_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram125_run box27686_1_gram125_left_eq box27686_1_gram125_right_eq box27686_1_gram126_checked box27686_1_gram129_checked

private def box27686_1_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram124_right.bind (run row27686Orientation.signs 8 0xa953954095415073547187a375a37031))).map Grid.toRows)
private def box27686_1_gram130_run0 : Option (Grid 12) := box27686_1_gram130_run0Rows.map Grid.ofRows
private theorem box27686_1_gram130_run0_eq : (box27686_1_gram124_right.bind (run row27686Orientation.signs 8 0xa953954095415073547187a375a37031)) = box27686_1_gram130_run0 := by decide +kernel

private theorem box27686_1_gram130_run : box27686_1_gram124_right.bind (run row27686Orientation.signs 8 0xa953954095415073547187a375a37031) = box27686_1_gram130_run0 :=
  box27686_1_gram130_run0_eq

private def box27686_1_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram130_run0 0 0 1 7 (-132902723294452) false).map Grid.toRows)
private def box27686_1_gram130_left : Option (Grid 12) := box27686_1_gram130_leftRows.map Grid.ofRows
private theorem box27686_1_gram130_left_eq : splitChild? row27686Orientation.signs box27686_1_gram130_run0 0 0 1 7 (-132902723294452) false = box27686_1_gram130_left := by decide +kernel

private def box27686_1_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram130_run0 0 0 1 7 (-132902723294452) true).map Grid.toRows)
private def box27686_1_gram130_right : Option (Grid 12) := box27686_1_gram130_rightRows.map Grid.ofRows
private theorem box27686_1_gram130_right_eq : splitChild? row27686Orientation.signs box27686_1_gram130_run0 0 0 1 7 (-132902723294452) true = box27686_1_gram130_right := by decide +kernel

private def box27686_1_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram130_left.bind (run row27686Orientation.signs 32 0x97b5b79575b3b793b783b5739573b753b3a9a9b895b8b7a885a7b375b5738573ba81b781b7a8b398b198b193b375b783a9739873b573b39887a375a38793b78398739173a35198409740b7a884a770548793547153714031984084a7437587a375a3879384939073a3519870a9409740a07380735073a471547153714371974175317031))).map Grid.toRows)
private def box27686_1_gram131_run0 : Option (Grid 12) := box27686_1_gram131_run0Rows.map Grid.ofRows
private theorem box27686_1_gram131_run0_eq : (box27686_1_gram130_left.bind (run row27686Orientation.signs 32 0x97b5b79575b3b793b783b5739573b753b3a9a9b895b8b7a885a7b375b5738573ba81b781b7a8b398b198b193b375b783a9739873b573b39887a375a38793b78398739173a35198409740b7a884a770548793547153714031984084a7437587a375a3879384939073a3519870a9409740a07380735073a471547153714371974175317031)) = box27686_1_gram131_run0 := by decide +kernel

private def box27686_1_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram131_run0.bind (run row27686Orientation.signs 32 0x97b5b79575b3b793b783b5739573b753b3a9a9b895b8b7a885a7b375b5738573ba81b781b7a8b398b198b193b375b783a9739873b573b39887a375a38793b78398739173))).map Grid.toRows)
private def box27686_1_gram131_run32 : Option (Grid 12) := box27686_1_gram131_run32Rows.map Grid.ofRows
private theorem box27686_1_gram131_run32_eq : (box27686_1_gram131_run0.bind (run row27686Orientation.signs 32 0x97b5b79575b3b793b783b5739573b753b3a9a9b895b8b7a885a7b375b5738573ba81b781b7a8b398b198b193b375b783a9739873b573b39887a375a38793b78398739173)) = box27686_1_gram131_run32 := by decide +kernel

private def box27686_1_gram131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram131_run32.bind (run row27686Orientation.signs 2 0x97b5b795))).map Grid.toRows)
private def box27686_1_gram131_run64 : Option (Grid 12) := box27686_1_gram131_run64Rows.map Grid.ofRows
private theorem box27686_1_gram131_run64_eq : (box27686_1_gram131_run32.bind (run row27686Orientation.signs 2 0x97b5b795)) = box27686_1_gram131_run64 := by decide +kernel

private theorem box27686_1_gram131_run : box27686_1_gram130_left.bind (run row27686Orientation.signs 66 0x97b5b79575b3b793b783b5739573b753b3a9a9b895b8b7a885a7b375b5738573ba81b781b7a8b398b198b193b375b783a9739873b573b39887a375a38793b78398739173a35198409740b7a884a770548793547153714031984084a7437587a375a3879384939073a3519870a9409740a07380735073a471547153714371974175317031) = box27686_1_gram131_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x97b5b79575b3b793b783b5739573b753b3a9a9b895b8b7a885a7b375b5738573ba81b781b7a8b398b198b193b375b783a9739873b573b39887a375a38793b78398739173a35198409740b7a884a770548793547153714031984084a7437587a375a3879384939073a3519870a9409740a07380735073a471547153714371974175317031 box27686_1_gram131_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x97b5b79575b3b793b783b5739573b753b3a9a9b895b8b7a885a7b375b5738573ba81b781b7a8b398b198b193b375b783a9739873b573b39887a375a38793b78398739173 box27686_1_gram131_run32_eq (box27686_1_gram131_run64_eq))

def box27686_1_gram131 : Tree 12 := .close 66 0x97b5b79575b3b793b783b5739573b753b3a9a9b895b8b7a885a7b375b5738573ba81b781b7a8b398b198b193b375b783a9739873b573b39887a375a38793b78398739173a35198409740b7a884a770548793547153714031984084a7437587a375a3879384939073a3519870a9409740a07380735073a471547153714371974175317031
private theorem box27686_1_gram131_checked : box27686_1_gram131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram130_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram131_run (by decide +kernel)

private def box27686_1_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram130_right.bind (run row27686Orientation.signs 8 0x87939871403197409143437197417031))).map Grid.toRows)
private def box27686_1_gram132_run0 : Option (Grid 12) := box27686_1_gram132_run0Rows.map Grid.ofRows
private theorem box27686_1_gram132_run0_eq : (box27686_1_gram130_right.bind (run row27686Orientation.signs 8 0x87939871403197409143437197417031)) = box27686_1_gram132_run0 := by decide +kernel

private theorem box27686_1_gram132_run : box27686_1_gram130_right.bind (run row27686Orientation.signs 8 0x87939871403197409143437197417031) = box27686_1_gram132_run0 :=
  box27686_1_gram132_run0_eq

private def box27686_1_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram132_run0 0 0 1 10 (180405787128448) false).map Grid.toRows)
private def box27686_1_gram132_left : Option (Grid 12) := box27686_1_gram132_leftRows.map Grid.ofRows
private theorem box27686_1_gram132_left_eq : splitChild? row27686Orientation.signs box27686_1_gram132_run0 0 0 1 10 (180405787128448) false = box27686_1_gram132_left := by decide +kernel

private def box27686_1_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram132_run0 0 0 1 10 (180405787128448) true).map Grid.toRows)
private def box27686_1_gram132_right : Option (Grid 12) := box27686_1_gram132_rightRows.map Grid.ofRows
private theorem box27686_1_gram132_right_eq : splitChild? row27686Orientation.signs box27686_1_gram132_run0 0 0 1 10 (180405787128448) true = box27686_1_gram132_right := by decide +kernel

private def box27686_1_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram132_left.bind (run row27686Orientation.signs 11 0xa940984080a384938471a341a04184a775a1a471a051))).map Grid.toRows)
private def box27686_1_gram133_run0 : Option (Grid 12) := box27686_1_gram133_run0Rows.map Grid.ofRows
private theorem box27686_1_gram133_run0_eq : (box27686_1_gram132_left.bind (run row27686Orientation.signs 11 0xa940984080a384938471a341a04184a775a1a471a051)) = box27686_1_gram133_run0 := by decide +kernel

private theorem box27686_1_gram133_run : box27686_1_gram132_left.bind (run row27686Orientation.signs 11 0xa940984080a384938471a341a04184a775a1a471a051) = box27686_1_gram133_run0 :=
  box27686_1_gram133_run0_eq

private def box27686_1_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram133_run0 0 0 3 7 (-2282539519435) false).map Grid.toRows)
private def box27686_1_gram133_left : Option (Grid 12) := box27686_1_gram133_leftRows.map Grid.ofRows
private theorem box27686_1_gram133_left_eq : splitChild? row27686Orientation.signs box27686_1_gram133_run0 0 0 3 7 (-2282539519435) false = box27686_1_gram133_left := by decide +kernel

private def box27686_1_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram133_run0 0 0 3 7 (-2282539519435) true).map Grid.toRows)
private def box27686_1_gram133_right : Option (Grid 12) := box27686_1_gram133_rightRows.map Grid.ofRows
private theorem box27686_1_gram133_right_eq : splitChild? row27686Orientation.signs box27686_1_gram133_run0 0 0 3 7 (-2282539519435) true = box27686_1_gram133_right := by decide +kernel

private def box27686_1_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram133_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b3a9a9b8b7a852b6b7938793a9739873b573ba819740b198b375b794b193b78397839873b5739173b398b79487a3879398735273a34140313270974087a375a343717031))).map Grid.toRows)
private def box27686_1_gram134_run0 : Option (Grid 12) := box27686_1_gram134_run0Rows.map Grid.ofRows
private theorem box27686_1_gram134_run0_eq : (box27686_1_gram133_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b3a9a9b8b7a852b6b7938793a9739873b573ba819740b198b375b794b193b78397839873b5739173b398b79487a3879398735273a34140313270974087a375a343717031)) = box27686_1_gram134_run0 := by decide +kernel

private def box27686_1_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram134_run0.bind (run row27686Orientation.signs 6 0xb265b573b273b753b3a9a9b8))).map Grid.toRows)
private def box27686_1_gram134_run32 : Option (Grid 12) := box27686_1_gram134_run32Rows.map Grid.ofRows
private theorem box27686_1_gram134_run32_eq : (box27686_1_gram134_run0.bind (run row27686Orientation.signs 6 0xb265b573b273b753b3a9a9b8)) = box27686_1_gram134_run32 := by decide +kernel

private theorem box27686_1_gram134_run : box27686_1_gram133_left.bind (run row27686Orientation.signs 38 0xb265b573b273b753b3a9a9b8b7a852b6b7938793a9739873b573ba819740b198b375b794b193b78397839873b5739173b398b79487a3879398735273a34140313270974087a375a343717031) = box27686_1_gram134_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb265b573b273b753b3a9a9b8b7a852b6b7938793a9739873b573ba819740b198b375b794b193b78397839873b5739173b398b79487a3879398735273a34140313270974087a375a343717031 box27686_1_gram134_run0_eq (box27686_1_gram134_run32_eq)

def box27686_1_gram134 : Tree 12 := .close 38 0xb265b573b273b753b3a9a9b8b7a852b6b7938793a9739873b573ba819740b198b375b794b193b78397839873b5739173b398b79487a3879398735273a34140313270974087a375a343717031
private theorem box27686_1_gram134_checked : box27686_1_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram133_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram134_run (by decide +kernel)

private def box27686_1_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram133_right.bind (run row27686Orientation.signs 32 0x53a2537252b6b26575a3b573b273a273b781a341a490a9b8b7a8b398b1988173ba81b1988793b193987391739740b375b783b573817390739740b7a8b3988793b78397839873527390733270974087a37031))).map Grid.toRows)
private def box27686_1_gram135_run0 : Option (Grid 12) := box27686_1_gram135_run0Rows.map Grid.ofRows
private theorem box27686_1_gram135_run0_eq : (box27686_1_gram133_right.bind (run row27686Orientation.signs 32 0x53a2537252b6b26575a3b573b273a273b781a341a490a9b8b7a8b398b1988173ba81b1988793b193987391739740b375b783b573817390739740b7a8b3988793b78397839873527390733270974087a37031)) = box27686_1_gram135_run0 := by decide +kernel

private def box27686_1_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram135_run0.bind (run row27686Orientation.signs 9 0x53a2537252b6b26575a3b573b273a273b781))).map Grid.toRows)
private def box27686_1_gram135_run32 : Option (Grid 12) := box27686_1_gram135_run32Rows.map Grid.ofRows
private theorem box27686_1_gram135_run32_eq : (box27686_1_gram135_run0.bind (run row27686Orientation.signs 9 0x53a2537252b6b26575a3b573b273a273b781)) = box27686_1_gram135_run32 := by decide +kernel

private theorem box27686_1_gram135_run : box27686_1_gram133_right.bind (run row27686Orientation.signs 41 0x53a2537252b6b26575a3b573b273a273b781a341a490a9b8b7a8b398b1988173ba81b1988793b193987391739740b375b783b573817390739740b7a8b3988793b78397839873527390733270974087a37031) = box27686_1_gram135_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x53a2537252b6b26575a3b573b273a273b781a341a490a9b8b7a8b398b1988173ba81b1988793b193987391739740b375b783b573817390739740b7a8b3988793b78397839873527390733270974087a37031 box27686_1_gram135_run0_eq (box27686_1_gram135_run32_eq)

def box27686_1_gram135 : Tree 12 := .close 41 0x53a2537252b6b26575a3b573b273a273b781a341a490a9b8b7a8b398b1988173ba81b1988793b193987391739740b375b783b573817390739740b7a8b3988793b78397839873527390733270974087a37031
private theorem box27686_1_gram135_checked : box27686_1_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram133_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram135_run (by decide +kernel)

def box27686_1_gram133 : Tree 12 := .split 11 0xa940984080a384938471a341a04184a775a1a471a051 3 7 (-2282539519435) box27686_1_gram134 box27686_1_gram135
private theorem box27686_1_gram133_checked : box27686_1_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram132_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram133_run box27686_1_gram133_left_eq box27686_1_gram133_right_eq box27686_1_gram134_checked box27686_1_gram135_checked

private def box27686_1_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram132_right.bind (run row27686Orientation.signs 32 0x43b9b4858475b3754375b7815471874185b995b8b1988493b1939873b5739573857385a1b7a8b3754375b79497a387a375a381a3ba83a983b783a35187419140b398849398738471547153719840974084a787a375a381a380a387a1a471a451a351a031))).map Grid.toRows)
private def box27686_1_gram136_run0 : Option (Grid 12) := box27686_1_gram136_run0Rows.map Grid.ofRows
private theorem box27686_1_gram136_run0_eq : (box27686_1_gram132_right.bind (run row27686Orientation.signs 32 0x43b9b4858475b3754375b7815471874185b995b8b1988493b1939873b5739573857385a1b7a8b3754375b79497a387a375a381a3ba83a983b783a35187419140b398849398738471547153719840974084a787a375a381a380a387a1a471a451a351a031)) = box27686_1_gram136_run0 := by decide +kernel

private def box27686_1_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram136_run0.bind (run row27686Orientation.signs 18 0x43b9b4858475b3754375b7815471874185b995b8b1988493b1939873b5739573857385a1))).map Grid.toRows)
private def box27686_1_gram136_run32 : Option (Grid 12) := box27686_1_gram136_run32Rows.map Grid.ofRows
private theorem box27686_1_gram136_run32_eq : (box27686_1_gram136_run0.bind (run row27686Orientation.signs 18 0x43b9b4858475b3754375b7815471874185b995b8b1988493b1939873b5739573857385a1)) = box27686_1_gram136_run32 := by decide +kernel

private theorem box27686_1_gram136_run : box27686_1_gram132_right.bind (run row27686Orientation.signs 50 0x43b9b4858475b3754375b7815471874185b995b8b1988493b1939873b5739573857385a1b7a8b3754375b79497a387a375a381a3ba83a983b783a35187419140b398849398738471547153719840974084a787a375a381a380a387a1a471a451a351a031) = box27686_1_gram136_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x43b9b4858475b3754375b7815471874185b995b8b1988493b1939873b5739573857385a1b7a8b3754375b79497a387a375a381a3ba83a983b783a35187419140b398849398738471547153719840974084a787a375a381a380a387a1a471a451a351a031 box27686_1_gram136_run0_eq (box27686_1_gram136_run32_eq)

def box27686_1_gram136 : Tree 12 := .close 50 0x43b9b4858475b3754375b7815471874185b995b8b1988493b1939873b5739573857385a1b7a8b3754375b79497a387a375a381a3ba83a983b783a35187419140b398849398738471547153719840974084a787a375a381a380a387a1a471a451a351a031
private theorem box27686_1_gram136_checked : box27686_1_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram132_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram136_run (by decide +kernel)

def box27686_1_gram132 : Tree 12 := .split 8 0x87939871403197409143437197417031 1 10 (180405787128448) box27686_1_gram133 box27686_1_gram136
private theorem box27686_1_gram132_checked : box27686_1_gram132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram130_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram132_run box27686_1_gram132_left_eq box27686_1_gram132_right_eq box27686_1_gram133_checked box27686_1_gram136_checked

def box27686_1_gram130 : Tree 12 := .split 8 0xa953954095415073547187a375a37031 1 7 (-132902723294452) box27686_1_gram131 box27686_1_gram132
private theorem box27686_1_gram130_checked : box27686_1_gram130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram124_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram130_run box27686_1_gram130_left_eq box27686_1_gram130_right_eq box27686_1_gram131_checked box27686_1_gram132_checked

def box27686_1_gram124 : Tree 12 := .split 6 0x437575a154a1a471a451a351 3 7 (-14426060611487) box27686_1_gram125 box27686_1_gram130
theorem box27686_1_gram124_checked : box27686_1_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram96_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram124_run box27686_1_gram124_left_eq box27686_1_gram124_right_eq box27686_1_gram125_checked box27686_1_gram130_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
