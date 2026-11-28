module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1049_left.bind (run row27686Orientation.signs 10 0x923097419541917350739143a471547143717031))).map Grid.toRows)
private def box27686_16_gram1050_run0 : Option (Grid 12) := box27686_16_gram1050_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1050_run0_eq : (box27686_16_gram1049_left.bind (run row27686Orientation.signs 10 0x923097419541917350739143a471547143717031)) = box27686_16_gram1050_run0 := by decide +kernel

private theorem box27686_16_gram1050_run : box27686_16_gram1049_left.bind (run row27686Orientation.signs 10 0x923097419541917350739143a471547143717031) = box27686_16_gram1050_run0 :=
  box27686_16_gram1050_run0_eq

private def box27686_16_gram1050_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1050_run0 0 0 3 7 (27866141072741) false).map Grid.toRows)
private def box27686_16_gram1050_left : Option (Grid 12) := box27686_16_gram1050_leftRows.map Grid.ofRows
private theorem box27686_16_gram1050_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1050_run0 0 0 3 7 (27866141072741) false = box27686_16_gram1050_left := by decide +kernel

private def box27686_16_gram1050_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1050_run0 0 0 3 7 (27866141072741) true).map Grid.toRows)
private def box27686_16_gram1050_right : Option (Grid 12) := box27686_16_gram1050_rightRows.map Grid.ofRows
private theorem box27686_16_gram1050_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1050_run0 0 0 3 7 (27866141072741) true = box27686_16_gram1050_right := by decide +kernel

private def box27686_16_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1050_left.bind (run row27686Orientation.signs 4 0x4031327043717031))).map Grid.toRows)
private def box27686_16_gram1051_run0 : Option (Grid 12) := box27686_16_gram1051_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1051_run0_eq : (box27686_16_gram1050_left.bind (run row27686Orientation.signs 4 0x4031327043717031)) = box27686_16_gram1051_run0 := by decide +kernel

private theorem box27686_16_gram1051_run : box27686_16_gram1050_left.bind (run row27686Orientation.signs 4 0x4031327043717031) = box27686_16_gram1051_run0 :=
  box27686_16_gram1051_run0_eq

private def box27686_16_gram1051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1051_run0 0 0 1 10 (172297390731938) false).map Grid.toRows)
private def box27686_16_gram1051_left : Option (Grid 12) := box27686_16_gram1051_leftRows.map Grid.ofRows
private theorem box27686_16_gram1051_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1051_run0 0 0 1 10 (172297390731938) false = box27686_16_gram1051_left := by decide +kernel

private def box27686_16_gram1051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1051_run0 0 0 1 10 (172297390731938) true).map Grid.toRows)
private def box27686_16_gram1051_right : Option (Grid 12) := box27686_16_gram1051_rightRows.map Grid.ofRows
private theorem box27686_16_gram1051_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1051_run0 0 0 1 10 (172297390731938) true = box27686_16_gram1051_right := by decide +kernel

private def box27686_16_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1051_left.bind (run row27686Orientation.signs 32 0x87a375a390a3a273a341403132a0a94043a7a983a273a051a341503132a0984043a78493a27384715371a341403132a0984084a743a787a375a380a3a27380a1a471a051a341))).map Grid.toRows)
private def box27686_16_gram1052_run0 : Option (Grid 12) := box27686_16_gram1052_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1052_run0_eq : (box27686_16_gram1051_left.bind (run row27686Orientation.signs 32 0x87a375a390a3a273a341403132a0a94043a7a983a273a051a341503132a0984043a78493a27384715371a341403132a0984084a743a787a375a380a3a27380a1a471a051a341)) = box27686_16_gram1052_run0 := by decide +kernel

private def box27686_16_gram1052_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1052_run0.bind (run row27686Orientation.signs 3 0x87a375a390a3))).map Grid.toRows)
private def box27686_16_gram1052_run32 : Option (Grid 12) := box27686_16_gram1052_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1052_run32_eq : (box27686_16_gram1052_run0.bind (run row27686Orientation.signs 3 0x87a375a390a3)) = box27686_16_gram1052_run32 := by decide +kernel

private theorem box27686_16_gram1052_run : box27686_16_gram1051_left.bind (run row27686Orientation.signs 35 0x87a375a390a3a273a341403132a0a94043a7a983a273a051a341503132a0984043a78493a27384715371a341403132a0984084a743a787a375a380a3a27380a1a471a051a341) = box27686_16_gram1052_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x87a375a390a3a273a341403132a0a94043a7a983a273a051a341503132a0984043a78493a27384715371a341403132a0984084a743a787a375a380a3a27380a1a471a051a341 box27686_16_gram1052_run0_eq (box27686_16_gram1052_run32_eq)

private def box27686_16_gram1052_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1052_run32 0 0 1 7 (-103035995500933) false).map Grid.toRows)
private def box27686_16_gram1052_left : Option (Grid 12) := box27686_16_gram1052_leftRows.map Grid.ofRows
private theorem box27686_16_gram1052_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1052_run32 0 0 1 7 (-103035995500933) false = box27686_16_gram1052_left := by decide +kernel

private def box27686_16_gram1052_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1052_run32 0 0 1 7 (-103035995500933) true).map Grid.toRows)
private def box27686_16_gram1052_right : Option (Grid 12) := box27686_16_gram1052_rightRows.map Grid.ofRows
private theorem box27686_16_gram1052_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1052_run32 0 0 1 7 (-103035995500933) true = box27686_16_gram1052_right := by decide +kernel

private def box27686_16_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1052_left.bind (run row27686Orientation.signs 32 0x529696a595629671a621762192a0a94096b852b661a5b2a392a390a3ba83b5739573a27352739173217376a2a0515031a621862132a09740b7a8b39861a5a67575a390a38193ba83b7839873a2738273917321735371a0515031a62132a0a94097409140b39861a5a67587a375a390a38793a9839873a2735371a051a34150314031a621a940974061a5a67575a3a2732173a073a47153714371703132a0))).map Grid.toRows)
private def box27686_16_gram1053_run0 : Option (Grid 12) := box27686_16_gram1053_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1053_run0_eq : (box27686_16_gram1052_left.bind (run row27686Orientation.signs 32 0x529696a595629671a621762192a0a94096b852b661a5b2a392a390a3ba83b5739573a27352739173217376a2a0515031a621862132a09740b7a8b39861a5a67575a390a38193ba83b7839873a2738273917321735371a0515031a62132a0a94097409140b39861a5a67587a375a390a38793a9839873a2735371a051a34150314031a621a940974061a5a67575a3a2732173a073a47153714371703132a0)) = box27686_16_gram1053_run0 := by decide +kernel

private def box27686_16_gram1053_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1053_run0.bind (run row27686Orientation.signs 32 0x529696a595629671a621762192a0a94096b852b661a5b2a392a390a3ba83b5739573a27352739173217376a2a0515031a621862132a09740b7a8b39861a5a67575a390a38193ba83b7839873a2738273917321735371a0515031a62132a0))).map Grid.toRows)
private def box27686_16_gram1053_run32 : Option (Grid 12) := box27686_16_gram1053_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1053_run32_eq : (box27686_16_gram1053_run0.bind (run row27686Orientation.signs 32 0x529696a595629671a621762192a0a94096b852b661a5b2a392a390a3ba83b5739573a27352739173217376a2a0515031a621862132a09740b7a8b39861a5a67575a390a38193ba83b7839873a2738273917321735371a0515031a62132a0)) = box27686_16_gram1053_run32 := by decide +kernel

private def box27686_16_gram1053_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1053_run32.bind (run row27686Orientation.signs 15 0x529696a595629671a621762192a0a94096b852b661a5b2a392a390a3ba83))).map Grid.toRows)
private def box27686_16_gram1053_run64 : Option (Grid 12) := box27686_16_gram1053_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1053_run64_eq : (box27686_16_gram1053_run32.bind (run row27686Orientation.signs 15 0x529696a595629671a621762192a0a94096b852b661a5b2a392a390a3ba83)) = box27686_16_gram1053_run64 := by decide +kernel

private theorem box27686_16_gram1053_run : box27686_16_gram1052_left.bind (run row27686Orientation.signs 79 0x529696a595629671a621762192a0a94096b852b661a5b2a392a390a3ba83b5739573a27352739173217376a2a0515031a621862132a09740b7a8b39861a5a67575a390a38193ba83b7839873a2738273917321735371a0515031a62132a0a94097409140b39861a5a67587a375a390a38793a9839873a2735371a051a34150314031a621a940974061a5a67575a3a2732173a073a47153714371703132a0) = box27686_16_gram1053_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x529696a595629671a621762192a0a94096b852b661a5b2a392a390a3ba83b5739573a27352739173217376a2a0515031a621862132a09740b7a8b39861a5a67575a390a38193ba83b7839873a2738273917321735371a0515031a62132a0a94097409140b39861a5a67587a375a390a38793a9839873a2735371a051a34150314031a621a940974061a5a67575a3a2732173a073a47153714371703132a0 box27686_16_gram1053_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x529696a595629671a621762192a0a94096b852b661a5b2a392a390a3ba83b5739573a27352739173217376a2a0515031a621862132a09740b7a8b39861a5a67575a390a38193ba83b7839873a2738273917321735371a0515031a62132a0 box27686_16_gram1053_run32_eq (box27686_16_gram1053_run64_eq))

def box27686_16_gram1053 : Tree 12 := .close 79 0x529696a595629671a621762192a0a94096b852b661a5b2a392a390a3ba83b5739573a27352739173217376a2a0515031a621862132a09740b7a8b39861a5a67575a390a38193ba83b7839873a2738273917321735371a0515031a62132a0a94097409140b39861a5a67587a375a390a38793a9839873a2735371a051a34150314031a621a940974061a5a67575a3a2732173a073a47153714371703132a0
private theorem box27686_16_gram1053_checked : box27686_16_gram1053.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1052_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1053_run (by decide +kernel)

private def box27686_16_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1052_right.bind (run row27686Orientation.signs 32 0x976576a3a6939573a95363729762956276919671762192a032a0a940974096b861a5a6514031a621862161a592a381a390a398739573a27382732173914376a2a62132a0a9409740914043a761a5a67587a375a390a3a2732173a6536352a051503132a0a940a273527363725371a051a3415031403132a043a775a3a273a3413270a4716371537143717031))).map Grid.toRows)
private def box27686_16_gram1054_run0 : Option (Grid 12) := box27686_16_gram1054_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1054_run0_eq : (box27686_16_gram1052_right.bind (run row27686Orientation.signs 32 0x976576a3a6939573a95363729762956276919671762192a032a0a940974096b861a5a6514031a621862161a592a381a390a398739573a27382732173914376a2a62132a0a9409740914043a761a5a67587a375a390a3a2732173a6536352a051503132a0a940a273527363725371a051a3415031403132a043a775a3a273a3413270a4716371537143717031)) = box27686_16_gram1054_run0 := by decide +kernel

private def box27686_16_gram1054_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1054_run0.bind (run row27686Orientation.signs 32 0x976576a3a6939573a95363729762956276919671762192a032a0a940974096b861a5a6514031a621862161a592a381a390a398739573a27382732173914376a2a62132a0a9409740914043a7))).map Grid.toRows)
private def box27686_16_gram1054_run32 : Option (Grid 12) := box27686_16_gram1054_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1054_run32_eq : (box27686_16_gram1054_run0.bind (run row27686Orientation.signs 32 0x976576a3a6939573a95363729762956276919671762192a032a0a940974096b861a5a6514031a621862161a592a381a390a398739573a27382732173914376a2a62132a0a9409740914043a7)) = box27686_16_gram1054_run32 := by decide +kernel

private def box27686_16_gram1054_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1054_run32.bind (run row27686Orientation.signs 6 0x976576a3a6939573a9536372))).map Grid.toRows)
private def box27686_16_gram1054_run64 : Option (Grid 12) := box27686_16_gram1054_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1054_run64_eq : (box27686_16_gram1054_run32.bind (run row27686Orientation.signs 6 0x976576a3a6939573a9536372)) = box27686_16_gram1054_run64 := by decide +kernel

private theorem box27686_16_gram1054_run : box27686_16_gram1052_right.bind (run row27686Orientation.signs 70 0x976576a3a6939573a95363729762956276919671762192a032a0a940974096b861a5a6514031a621862161a592a381a390a398739573a27382732173914376a2a62132a0a9409740914043a761a5a67587a375a390a3a2732173a6536352a051503132a0a940a273527363725371a051a3415031403132a043a775a3a273a3413270a4716371537143717031) = box27686_16_gram1054_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x976576a3a6939573a95363729762956276919671762192a032a0a940974096b861a5a6514031a621862161a592a381a390a398739573a27382732173914376a2a62132a0a9409740914043a761a5a67587a375a390a3a2732173a6536352a051503132a0a940a273527363725371a051a3415031403132a043a775a3a273a3413270a4716371537143717031 box27686_16_gram1054_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x976576a3a6939573a95363729762956276919671762192a032a0a940974096b861a5a6514031a621862161a592a381a390a398739573a27382732173914376a2a62132a0a9409740914043a7 box27686_16_gram1054_run32_eq (box27686_16_gram1054_run64_eq))

def box27686_16_gram1054 : Tree 12 := .close 70 0x976576a3a6939573a95363729762956276919671762192a032a0a940974096b861a5a6514031a621862161a592a381a390a398739573a27382732173914376a2a62132a0a9409740914043a761a5a67587a375a390a3a2732173a6536352a051503132a0a940a273527363725371a051a3415031403132a043a775a3a273a3413270a4716371537143717031
private theorem box27686_16_gram1054_checked : box27686_16_gram1054.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1052_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1054_run (by decide +kernel)

def box27686_16_gram1052 : Tree 12 := .split 35 0x87a375a390a3a273a341403132a0a94043a7a983a273a051a341503132a0984043a78493a27384715371a341403132a0984084a743a787a375a380a3a27380a1a471a051a341 1 7 (-103035995500933) box27686_16_gram1053 box27686_16_gram1054
private theorem box27686_16_gram1052_checked : box27686_16_gram1052.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1051_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1052_run box27686_16_gram1052_left_eq box27686_16_gram1052_right_eq box27686_16_gram1053_checked box27686_16_gram1054_checked

private def box27686_16_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1051_right.bind (run row27686Orientation.signs 32 0xb753b562b781b2a8b398b198b265ba93b193a9739873b573a27382735273914387a153a1ba81b781a34132a0a940984097409140b7a8b3a8b1a843a787a375a381a380a370a3b193ba83a273914387a153a1a471a341a0317031403132a0b3a884a743a787a381a371a3a273a471a051a341a031))).map Grid.toRows)
private def box27686_16_gram1055_run0 : Option (Grid 12) := box27686_16_gram1055_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1055_run0_eq : (box27686_16_gram1051_right.bind (run row27686Orientation.signs 32 0xb753b562b781b2a8b398b198b265ba93b193a9739873b573a27382735273914387a153a1ba81b781a34132a0a940984097409140b7a8b3a8b1a843a787a375a381a380a370a3b193ba83a273914387a153a1a471a341a0317031403132a0b3a884a743a787a381a371a3a273a471a051a341a031)) = box27686_16_gram1055_run0 := by decide +kernel

private def box27686_16_gram1055_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1055_run0.bind (run row27686Orientation.signs 26 0xb753b562b781b2a8b398b198b265ba93b193a9739873b573a27382735273914387a153a1ba81b781a34132a0a940984097409140))).map Grid.toRows)
private def box27686_16_gram1055_run32 : Option (Grid 12) := box27686_16_gram1055_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1055_run32_eq : (box27686_16_gram1055_run0.bind (run row27686Orientation.signs 26 0xb753b562b781b2a8b398b198b265ba93b193a9739873b573a27382735273914387a153a1ba81b781a34132a0a940984097409140)) = box27686_16_gram1055_run32 := by decide +kernel

private theorem box27686_16_gram1055_run : box27686_16_gram1051_right.bind (run row27686Orientation.signs 58 0xb753b562b781b2a8b398b198b265ba93b193a9739873b573a27382735273914387a153a1ba81b781a34132a0a940984097409140b7a8b3a8b1a843a787a375a381a380a370a3b193ba83a273914387a153a1a471a341a0317031403132a0b3a884a743a787a381a371a3a273a471a051a341a031) = box27686_16_gram1055_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xb753b562b781b2a8b398b198b265ba93b193a9739873b573a27382735273914387a153a1ba81b781a34132a0a940984097409140b7a8b3a8b1a843a787a375a381a380a370a3b193ba83a273914387a153a1a471a341a0317031403132a0b3a884a743a787a381a371a3a273a471a051a341a031 box27686_16_gram1055_run0_eq (box27686_16_gram1055_run32_eq)

def box27686_16_gram1055 : Tree 12 := .close 58 0xb753b562b781b2a8b398b198b265ba93b193a9739873b573a27382735273914387a153a1ba81b781a34132a0a940984097409140b7a8b3a8b1a843a787a375a381a380a370a3b193ba83a273914387a153a1a471a341a0317031403132a0b3a884a743a787a381a371a3a273a471a051a341a031
private theorem box27686_16_gram1055_checked : box27686_16_gram1055.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1051_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1055_run (by decide +kernel)

def box27686_16_gram1051 : Tree 12 := .split 4 0x4031327043717031 1 10 (172297390731938) box27686_16_gram1052 box27686_16_gram1055
private theorem box27686_16_gram1051_checked : box27686_16_gram1051.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1050_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1051_run box27686_16_gram1051_left_eq box27686_16_gram1051_right_eq box27686_16_gram1052_checked box27686_16_gram1055_checked

private def box27686_16_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1050_right.bind (run row27686Orientation.signs 29 0xa273537132a043a775a3a2735371a34132a0984043a775a38493a2738471a341403132a0984084a743a787a3a2738073a051a34187a343717031))).map Grid.toRows)
private def box27686_16_gram1056_run0 : Option (Grid 12) := box27686_16_gram1056_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1056_run0_eq : (box27686_16_gram1050_right.bind (run row27686Orientation.signs 29 0xa273537132a043a775a3a2735371a34132a0984043a775a38493a2738471a341403132a0984084a743a787a3a2738073a051a34187a343717031)) = box27686_16_gram1056_run0 := by decide +kernel

private theorem box27686_16_gram1056_run : box27686_16_gram1050_right.bind (run row27686Orientation.signs 29 0xa273537132a043a775a3a2735371a34132a0984043a775a38493a2738471a341403132a0984084a743a787a3a2738073a051a34187a343717031) = box27686_16_gram1056_run0 :=
  box27686_16_gram1056_run0_eq

private def box27686_16_gram1056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1056_run0 0 0 1 10 (172297390731938) false).map Grid.toRows)
private def box27686_16_gram1056_left : Option (Grid 12) := box27686_16_gram1056_leftRows.map Grid.ofRows
private theorem box27686_16_gram1056_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1056_run0 0 0 1 10 (172297390731938) false = box27686_16_gram1056_left := by decide +kernel

private def box27686_16_gram1056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1056_run0 0 0 1 10 (172297390731938) true).map Grid.toRows)
private def box27686_16_gram1056_right : Option (Grid 12) := box27686_16_gram1056_rightRows.map Grid.ofRows
private theorem box27686_16_gram1056_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1056_run0 0 0 1 10 (172297390731938) true = box27686_16_gram1056_right := by decide +kernel

private def box27686_16_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1056_left.bind (run row27686Orientation.signs 32 0xb3a8ba98b39898b696a5a965a693957395629671a65186217621632192a032a0a9409740914096b861a575a392a390a370a3a9839873a27352732173914376a2a651a051a3415031a621862132a0a940974061a581a390a3a27382734031a62132a0a94043a761a5a67587a375a390a3a2732173a65363525371a051a3415031403132a0a94043a775a370a3a983a273527363725371a34132a043a775a3a273a471a051a34132a0))).map Grid.toRows)
private def box27686_16_gram1057_run0 : Option (Grid 12) := box27686_16_gram1057_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1057_run0_eq : (box27686_16_gram1056_left.bind (run row27686Orientation.signs 32 0xb3a8ba98b39898b696a5a965a693957395629671a65186217621632192a032a0a9409740914096b861a575a392a390a370a3a9839873a27352732173914376a2a651a051a3415031a621862132a0a940974061a581a390a3a27382734031a62132a0a94043a761a5a67587a375a390a3a2732173a65363525371a051a3415031403132a0a94043a775a370a3a983a273527363725371a34132a043a775a3a273a471a051a34132a0)) = box27686_16_gram1057_run0 := by decide +kernel

private def box27686_16_gram1057_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1057_run0.bind (run row27686Orientation.signs 32 0xb3a8ba98b39898b696a5a965a693957395629671a65186217621632192a032a0a9409740914096b861a575a392a390a370a3a9839873a27352732173914376a2a651a051a3415031a621862132a0a940974061a581a390a3a27382734031a62132a0a94043a761a5))).map Grid.toRows)
private def box27686_16_gram1057_run32 : Option (Grid 12) := box27686_16_gram1057_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1057_run32_eq : (box27686_16_gram1057_run0.bind (run row27686Orientation.signs 32 0xb3a8ba98b39898b696a5a965a693957395629671a65186217621632192a032a0a9409740914096b861a575a392a390a370a3a9839873a27352732173914376a2a651a051a3415031a621862132a0a940974061a581a390a3a27382734031a62132a0a94043a761a5)) = box27686_16_gram1057_run32 := by decide +kernel

private def box27686_16_gram1057_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1057_run32.bind (run row27686Orientation.signs 20 0xb3a8ba98b39898b696a5a965a693957395629671a65186217621632192a032a0a9409740914096b8))).map Grid.toRows)
private def box27686_16_gram1057_run64 : Option (Grid 12) := box27686_16_gram1057_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1057_run64_eq : (box27686_16_gram1057_run32.bind (run row27686Orientation.signs 20 0xb3a8ba98b39898b696a5a965a693957395629671a65186217621632192a032a0a9409740914096b8)) = box27686_16_gram1057_run64 := by decide +kernel

private theorem box27686_16_gram1057_run : box27686_16_gram1056_left.bind (run row27686Orientation.signs 84 0xb3a8ba98b39898b696a5a965a693957395629671a65186217621632192a032a0a9409740914096b861a575a392a390a370a3a9839873a27352732173914376a2a651a051a3415031a621862132a0a940974061a581a390a3a27382734031a62132a0a94043a761a5a67587a375a390a3a2732173a65363525371a051a3415031403132a0a94043a775a370a3a983a273527363725371a34132a043a775a3a273a471a051a34132a0) = box27686_16_gram1057_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0xb3a8ba98b39898b696a5a965a693957395629671a65186217621632192a032a0a9409740914096b861a575a392a390a370a3a9839873a27352732173914376a2a651a051a3415031a621862132a0a940974061a581a390a3a27382734031a62132a0a94043a761a5a67587a375a390a3a2732173a65363525371a051a3415031403132a0a94043a775a370a3a983a273527363725371a34132a043a775a3a273a471a051a34132a0 box27686_16_gram1057_run0_eq (run_from_eq row27686Orientation.signs 32 20 0xb3a8ba98b39898b696a5a965a693957395629671a65186217621632192a032a0a9409740914096b861a575a392a390a370a3a9839873a27352732173914376a2a651a051a3415031a621862132a0a940974061a581a390a3a27382734031a62132a0a94043a761a5 box27686_16_gram1057_run32_eq (box27686_16_gram1057_run64_eq))

def box27686_16_gram1057 : Tree 12 := .close 84 0xb3a8ba98b39898b696a5a965a693957395629671a65186217621632192a032a0a9409740914096b861a575a392a390a370a3a9839873a27352732173914376a2a651a051a3415031a621862132a0a940974061a581a390a3a27382734031a62132a0a94043a761a5a67587a375a390a3a2732173a65363525371a051a3415031403132a0a94043a775a370a3a983a273527363725371a34132a043a775a3a273a471a051a34132a0
private theorem box27686_16_gram1057_checked : box27686_16_gram1057.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1056_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1057_run (by decide +kernel)

private def box27686_16_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1056_right.bind (run row27686Orientation.signs 32 0xb261b2a8b1a8b19861a581a321a3ba93b193a983a97398738273a65391436352a34132a09740b3a843a7a67587a375a352a390a370a3ba83a273637253a1a341a031403132a0a94043a7a27382a1a471a051a341a03132a0))).map Grid.toRows)
private def box27686_16_gram1058_run0 : Option (Grid 12) := box27686_16_gram1058_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1058_run0_eq : (box27686_16_gram1056_right.bind (run row27686Orientation.signs 32 0xb261b2a8b1a8b19861a581a321a3ba93b193a983a97398738273a65391436352a34132a09740b3a843a7a67587a375a352a390a370a3ba83a273637253a1a341a031403132a0a94043a7a27382a1a471a051a341a03132a0)) = box27686_16_gram1058_run0 := by decide +kernel

private def box27686_16_gram1058_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1058_run0.bind (run row27686Orientation.signs 12 0xb261b2a8b1a8b19861a581a321a3ba93b193a983a9739873))).map Grid.toRows)
private def box27686_16_gram1058_run32 : Option (Grid 12) := box27686_16_gram1058_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1058_run32_eq : (box27686_16_gram1058_run0.bind (run row27686Orientation.signs 12 0xb261b2a8b1a8b19861a581a321a3ba93b193a983a9739873)) = box27686_16_gram1058_run32 := by decide +kernel

private theorem box27686_16_gram1058_run : box27686_16_gram1056_right.bind (run row27686Orientation.signs 44 0xb261b2a8b1a8b19861a581a321a3ba93b193a983a97398738273a65391436352a34132a09740b3a843a7a67587a375a352a390a370a3ba83a273637253a1a341a031403132a0a94043a7a27382a1a471a051a341a03132a0) = box27686_16_gram1058_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0xb261b2a8b1a8b19861a581a321a3ba93b193a983a97398738273a65391436352a34132a09740b3a843a7a67587a375a352a390a370a3ba83a273637253a1a341a031403132a0a94043a7a27382a1a471a051a341a03132a0 box27686_16_gram1058_run0_eq (box27686_16_gram1058_run32_eq)

def box27686_16_gram1058 : Tree 12 := .close 44 0xb261b2a8b1a8b19861a581a321a3ba93b193a983a97398738273a65391436352a34132a09740b3a843a7a67587a375a352a390a370a3ba83a273637253a1a341a031403132a0a94043a7a27382a1a471a051a341a03132a0
private theorem box27686_16_gram1058_checked : box27686_16_gram1058.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1056_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1058_run (by decide +kernel)

def box27686_16_gram1056 : Tree 12 := .split 29 0xa273537132a043a775a3a2735371a34132a0984043a775a38493a2738471a341403132a0984084a743a787a3a2738073a051a34187a343717031 1 10 (172297390731938) box27686_16_gram1057 box27686_16_gram1058
private theorem box27686_16_gram1056_checked : box27686_16_gram1056.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1050_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1056_run box27686_16_gram1056_left_eq box27686_16_gram1056_right_eq box27686_16_gram1057_checked box27686_16_gram1058_checked

def box27686_16_gram1050 : Tree 12 := .split 10 0x923097419541917350739143a471547143717031 3 7 (27866141072741) box27686_16_gram1051 box27686_16_gram1056
theorem box27686_16_gram1050_checked : box27686_16_gram1050.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1049_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1050_run box27686_16_gram1050_left_eq box27686_16_gram1050_right_eq box27686_16_gram1051_checked box27686_16_gram1056_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
