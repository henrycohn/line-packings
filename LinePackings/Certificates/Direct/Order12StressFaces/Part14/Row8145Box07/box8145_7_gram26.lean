module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box07.Bounds

/-! # Gram checks for row 8145 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8145_7_gram26_run : box8145_7_gram0_right.bind (run row8145Orientation.signs 0 0x0) = box8145_7_gram0_right :=
  run_from_zero row8145Orientation.signs 0 box8145_7_gram0_right

private def box8145_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram0_right 0 0 4 5 (113944985933378) false).map Grid.toRows)
private def box8145_7_gram26_left : Option (Grid 12) := box8145_7_gram26_leftRows.map Grid.ofRows
private theorem box8145_7_gram26_left_eq : splitChild? row8145Orientation.signs box8145_7_gram0_right 0 0 4 5 (113944985933378) false = box8145_7_gram26_left := by decide +kernel

private def box8145_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram0_right 0 0 4 5 (113944985933378) true).map Grid.toRows)
private def box8145_7_gram26_right : Option (Grid 12) := box8145_7_gram26_rightRows.map Grid.ofRows
private theorem box8145_7_gram26_right_eq : splitChild? row8145Orientation.signs box8145_7_gram0_right 0 0 4 5 (113944985933378) true = box8145_7_gram26_right := by decide +kernel

private theorem box8145_7_gram27_run : box8145_7_gram26_left.bind (run row8145Orientation.signs 0 0x0) = box8145_7_gram26_left :=
  run_from_zero row8145Orientation.signs 0 box8145_7_gram26_left

private def box8145_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram26_left 0 0 5 6 (110825637912519) false).map Grid.toRows)
private def box8145_7_gram27_left : Option (Grid 12) := box8145_7_gram27_leftRows.map Grid.ofRows
private theorem box8145_7_gram27_left_eq : splitChild? row8145Orientation.signs box8145_7_gram26_left 0 0 5 6 (110825637912519) false = box8145_7_gram27_left := by decide +kernel

private def box8145_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram26_left 0 0 5 6 (110825637912519) true).map Grid.toRows)
private def box8145_7_gram27_right : Option (Grid 12) := box8145_7_gram27_rightRows.map Grid.ofRows
private theorem box8145_7_gram27_right_eq : splitChild? row8145Orientation.signs box8145_7_gram26_left 0 0 5 6 (110825637912519) true = box8145_7_gram27_right := by decide +kernel

private theorem box8145_7_gram28_run : box8145_7_gram27_left.bind (run row8145Orientation.signs 0 0x0) = box8145_7_gram27_left :=
  run_from_zero row8145Orientation.signs 0 box8145_7_gram27_left

private def box8145_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram27_left 0 0 1 5 (132992895615604) false).map Grid.toRows)
private def box8145_7_gram28_left : Option (Grid 12) := box8145_7_gram28_leftRows.map Grid.ofRows
private theorem box8145_7_gram28_left_eq : splitChild? row8145Orientation.signs box8145_7_gram27_left 0 0 1 5 (132992895615604) false = box8145_7_gram28_left := by decide +kernel

private def box8145_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram27_left 0 0 1 5 (132992895615604) true).map Grid.toRows)
private def box8145_7_gram28_right : Option (Grid 12) := box8145_7_gram28_rightRows.map Grid.ofRows
private theorem box8145_7_gram28_right_eq : splitChild? row8145Orientation.signs box8145_7_gram27_left 0 0 1 5 (132992895615604) true = box8145_7_gram28_right := by decide +kernel

private theorem box8145_7_gram29_run : box8145_7_gram28_left.bind (run row8145Orientation.signs 0 0x0) = box8145_7_gram28_left :=
  run_from_zero row8145Orientation.signs 0 box8145_7_gram28_left

private def box8145_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram28_left 0 0 4 5 (67545793703079) false).map Grid.toRows)
private def box8145_7_gram29_left : Option (Grid 12) := box8145_7_gram29_leftRows.map Grid.ofRows
private theorem box8145_7_gram29_left_eq : splitChild? row8145Orientation.signs box8145_7_gram28_left 0 0 4 5 (67545793703079) false = box8145_7_gram29_left := by decide +kernel

private def box8145_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram28_left 0 0 4 5 (67545793703079) true).map Grid.toRows)
private def box8145_7_gram29_right : Option (Grid 12) := box8145_7_gram29_rightRows.map Grid.ofRows
private theorem box8145_7_gram29_right_eq : splitChild? row8145Orientation.signs box8145_7_gram28_left 0 0 4 5 (67545793703079) true = box8145_7_gram29_right := by decide +kernel

private theorem box8145_7_gram30_run : box8145_7_gram29_left.bind (run row8145Orientation.signs 0 0x0) = box8145_7_gram29_left :=
  run_from_zero row8145Orientation.signs 0 box8145_7_gram29_left

private def box8145_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram29_left 0 0 5 6 (65986119692649) false).map Grid.toRows)
private def box8145_7_gram30_left : Option (Grid 12) := box8145_7_gram30_leftRows.map Grid.ofRows
private theorem box8145_7_gram30_left_eq : splitChild? row8145Orientation.signs box8145_7_gram29_left 0 0 5 6 (65986119692649) false = box8145_7_gram30_left := by decide +kernel

private def box8145_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram29_left 0 0 5 6 (65986119692649) true).map Grid.toRows)
private def box8145_7_gram30_right : Option (Grid 12) := box8145_7_gram30_rightRows.map Grid.ofRows
private theorem box8145_7_gram30_right_eq : splitChild? row8145Orientation.signs box8145_7_gram29_left 0 0 5 6 (65986119692649) true = box8145_7_gram30_right := by decide +kernel

private def box8145_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram30_left.bind (run row8145Orientation.signs 4 0xa652a26565a2a265))).map Grid.toRows)
private def box8145_7_gram31_run0 : Option (Grid 12) := box8145_7_gram31_run0Rows.map Grid.ofRows
private theorem box8145_7_gram31_run0_eq : (box8145_7_gram30_left.bind (run row8145Orientation.signs 4 0xa652a26565a2a265)) = box8145_7_gram31_run0 := by decide +kernel

private theorem box8145_7_gram31_run : box8145_7_gram30_left.bind (run row8145Orientation.signs 4 0xa652a26565a2a265) = box8145_7_gram31_run0 :=
  box8145_7_gram31_run0_eq

def box8145_7_gram31 : Tree 12 := .close 4 0xa652a26565a2a265
private theorem box8145_7_gram31_checked : box8145_7_gram31.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box8145_7_gram31_run (by decide +kernel)

private def box8145_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram30_right.bind (run row8145Orientation.signs 2 0xb465a265))).map Grid.toRows)
private def box8145_7_gram32_run0 : Option (Grid 12) := box8145_7_gram32_run0Rows.map Grid.ofRows
private theorem box8145_7_gram32_run0_eq : (box8145_7_gram30_right.bind (run row8145Orientation.signs 2 0xb465a265)) = box8145_7_gram32_run0 := by decide +kernel

private theorem box8145_7_gram32_run : box8145_7_gram30_right.bind (run row8145Orientation.signs 2 0xb465a265) = box8145_7_gram32_run0 :=
  box8145_7_gram32_run0_eq

private def box8145_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram32_run0 0 0 1 5 (96117658226418) false).map Grid.toRows)
private def box8145_7_gram32_left : Option (Grid 12) := box8145_7_gram32_leftRows.map Grid.ofRows
private theorem box8145_7_gram32_left_eq : splitChild? row8145Orientation.signs box8145_7_gram32_run0 0 0 1 5 (96117658226418) false = box8145_7_gram32_left := by decide +kernel

private def box8145_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram32_run0 0 0 1 5 (96117658226418) true).map Grid.toRows)
private def box8145_7_gram32_right : Option (Grid 12) := box8145_7_gram32_rightRows.map Grid.ofRows
private theorem box8145_7_gram32_right_eq : splitChild? row8145Orientation.signs box8145_7_gram32_run0 0 0 1 5 (96117658226418) true = box8145_7_gram32_right := by decide +kernel

private def box8145_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram32_left.bind (run row8145Orientation.signs 13 0x3240431050424051504240513210504240515042405150424051))).map Grid.toRows)
private def box8145_7_gram33_run0 : Option (Grid 12) := box8145_7_gram33_run0Rows.map Grid.ofRows
private theorem box8145_7_gram33_run0_eq : (box8145_7_gram32_left.bind (run row8145Orientation.signs 13 0x3240431050424051504240513210504240515042405150424051)) = box8145_7_gram33_run0 := by decide +kernel

private theorem box8145_7_gram33_run : box8145_7_gram32_left.bind (run row8145Orientation.signs 13 0x3240431050424051504240513210504240515042405150424051) = box8145_7_gram33_run0 :=
  box8145_7_gram33_run0_eq

private def box8145_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram33_run0 0 0 4 5 (44346197587929) false).map Grid.toRows)
private def box8145_7_gram33_left : Option (Grid 12) := box8145_7_gram33_leftRows.map Grid.ofRows
private theorem box8145_7_gram33_left_eq : splitChild? row8145Orientation.signs box8145_7_gram33_run0 0 0 4 5 (44346197587929) false = box8145_7_gram33_left := by decide +kernel

private def box8145_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram33_run0 0 0 4 5 (44346197587929) true).map Grid.toRows)
private def box8145_7_gram33_right : Option (Grid 12) := box8145_7_gram33_rightRows.map Grid.ofRows
private theorem box8145_7_gram33_right_eq : splitChild? row8145Orientation.signs box8145_7_gram33_run0 0 0 4 5 (44346197587929) true = box8145_7_gram33_right := by decide +kernel

private def box8145_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram33_left.bind (run row8145Orientation.signs 32 0x42737263745372437482438263524351425175415341824172417431632153402130321082a52184726471a3748371838143438283424351534182418540534082a5a18481924382a3628032854082a58032824180416321854082a5925421548192a452615283425042803243514251405182418540534021304310321081b582a5834250428032435142514051824180418540534021304310321081b58342504280324351425140515341824180415340213043103210b1a981b592542154a16261528342504243514251405153415340213043103210b1a9a38782a6b1542154a162a152615283425042425140515341824121306320321086b982a6b4958694b19496549154215460545042405150412130))).map Grid.toRows)
private def box8145_7_gram34_run0 : Option (Grid 12) := box8145_7_gram34_run0Rows.map Grid.ofRows
private theorem box8145_7_gram34_run0_eq : (box8145_7_gram33_left.bind (run row8145Orientation.signs 32 0x42737263745372437482438263524351425175415341824172417431632153402130321082a52184726471a3748371838143438283424351534182418540534082a5a18481924382a3628032854082a58032824180416321854082a5925421548192a452615283425042803243514251405182418540534021304310321081b582a5834250428032435142514051824180418540534021304310321081b58342504280324351425140515341824180415340213043103210b1a981b592542154a16261528342504243514251405153415340213043103210b1a9a38782a6b1542154a162a152615283425042425140515341824121306320321086b982a6b4958694b19496549154215460545042405150412130)) = box8145_7_gram34_run0 := by decide +kernel

private def box8145_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram34_run0.bind (run row8145Orientation.signs 32 0x42737263745372437482438263524351425175415341824172417431632153402130321082a52184726471a3748371838143438283424351534182418540534082a5a18481924382a3628032854082a58032824180416321854082a5925421548192a452615283425042803243514251405182418540534021304310321081b582a5834250428032435142514051824180418540534021304310321081b58342504280324351425140515341824180415340213043103210b1a981b592542154a162615283425042435142514051534153402130))).map Grid.toRows)
private def box8145_7_gram34_run32 : Option (Grid 12) := box8145_7_gram34_run32Rows.map Grid.ofRows
private theorem box8145_7_gram34_run32_eq : (box8145_7_gram34_run0.bind (run row8145Orientation.signs 32 0x42737263745372437482438263524351425175415341824172417431632153402130321082a52184726471a3748371838143438283424351534182418540534082a5a18481924382a3628032854082a58032824180416321854082a5925421548192a452615283425042803243514251405182418540534021304310321081b582a5834250428032435142514051824180418540534021304310321081b58342504280324351425140515341824180415340213043103210b1a981b592542154a162615283425042435142514051534153402130)) = box8145_7_gram34_run32 := by decide +kernel

private def box8145_7_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram34_run32.bind (run row8145Orientation.signs 32 0x42737263745372437482438263524351425175415341824172417431632153402130321082a52184726471a3748371838143438283424351534182418540534082a5a18481924382a3628032854082a58032824180416321854082a5925421548192a452615283425042803243514251405182418540534021304310321081b582a5834250428032435142514051824180418540))).map Grid.toRows)
private def box8145_7_gram34_run64 : Option (Grid 12) := box8145_7_gram34_run64Rows.map Grid.ofRows
private theorem box8145_7_gram34_run64_eq : (box8145_7_gram34_run32.bind (run row8145Orientation.signs 32 0x42737263745372437482438263524351425175415341824172417431632153402130321082a52184726471a3748371838143438283424351534182418540534082a5a18481924382a3628032854082a58032824180416321854082a5925421548192a452615283425042803243514251405182418540534021304310321081b582a5834250428032435142514051824180418540)) = box8145_7_gram34_run64 := by decide +kernel

private def box8145_7_gram34_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram34_run64.bind (run row8145Orientation.signs 32 0x42737263745372437482438263524351425175415341824172417431632153402130321082a52184726471a3748371838143438283424351534182418540534082a5a18481924382a3628032854082a580328241))).map Grid.toRows)
private def box8145_7_gram34_run96 : Option (Grid 12) := box8145_7_gram34_run96Rows.map Grid.ofRows
private theorem box8145_7_gram34_run96_eq : (box8145_7_gram34_run64.bind (run row8145Orientation.signs 32 0x42737263745372437482438263524351425175415341824172417431632153402130321082a52184726471a3748371838143438283424351534182418540534082a5a18481924382a3628032854082a580328241)) = box8145_7_gram34_run96 := by decide +kernel

private def box8145_7_gram34_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram34_run96.bind (run row8145Orientation.signs 10 0x4273726374537243748243826352435142517541))).map Grid.toRows)
private def box8145_7_gram34_run128 : Option (Grid 12) := box8145_7_gram34_run128Rows.map Grid.ofRows
private theorem box8145_7_gram34_run128_eq : (box8145_7_gram34_run96.bind (run row8145Orientation.signs 10 0x4273726374537243748243826352435142517541)) = box8145_7_gram34_run128 := by decide +kernel

private theorem box8145_7_gram34_run : box8145_7_gram33_left.bind (run row8145Orientation.signs 138 0x42737263745372437482438263524351425175415341824172417431632153402130321082a52184726471a3748371838143438283424351534182418540534082a5a18481924382a3628032854082a58032824180416321854082a5925421548192a452615283425042803243514251405182418540534021304310321081b582a5834250428032435142514051824180418540534021304310321081b58342504280324351425140515341824180415340213043103210b1a981b592542154a16261528342504243514251405153415340213043103210b1a9a38782a6b1542154a162a152615283425042425140515341824121306320321086b982a6b4958694b19496549154215460545042405150412130) = box8145_7_gram34_run128 :=
  run_from_eq row8145Orientation.signs 32 106 0x42737263745372437482438263524351425175415341824172417431632153402130321082a52184726471a3748371838143438283424351534182418540534082a5a18481924382a3628032854082a58032824180416321854082a5925421548192a452615283425042803243514251405182418540534021304310321081b582a5834250428032435142514051824180418540534021304310321081b58342504280324351425140515341824180415340213043103210b1a981b592542154a16261528342504243514251405153415340213043103210b1a9a38782a6b1542154a162a152615283425042425140515341824121306320321086b982a6b4958694b19496549154215460545042405150412130 box8145_7_gram34_run0_eq (run_from_eq row8145Orientation.signs 32 74 0x42737263745372437482438263524351425175415341824172417431632153402130321082a52184726471a3748371838143438283424351534182418540534082a5a18481924382a3628032854082a58032824180416321854082a5925421548192a452615283425042803243514251405182418540534021304310321081b582a5834250428032435142514051824180418540534021304310321081b58342504280324351425140515341824180415340213043103210b1a981b592542154a162615283425042435142514051534153402130 box8145_7_gram34_run32_eq (run_from_eq row8145Orientation.signs 32 42 0x42737263745372437482438263524351425175415341824172417431632153402130321082a52184726471a3748371838143438283424351534182418540534082a5a18481924382a3628032854082a58032824180416321854082a5925421548192a452615283425042803243514251405182418540534021304310321081b582a5834250428032435142514051824180418540 box8145_7_gram34_run64_eq (run_from_eq row8145Orientation.signs 32 10 0x42737263745372437482438263524351425175415341824172417431632153402130321082a52184726471a3748371838143438283424351534182418540534082a5a18481924382a3628032854082a580328241 box8145_7_gram34_run96_eq (box8145_7_gram34_run128_eq))))

def box8145_7_gram34 : Tree 12 := .close 138 0x42737263745372437482438263524351425175415341824172417431632153402130321082a52184726471a3748371838143438283424351534182418540534082a5a18481924382a3628032854082a58032824180416321854082a5925421548192a452615283425042803243514251405182418540534021304310321081b582a5834250428032435142514051824180418540534021304310321081b58342504280324351425140515341824180415340213043103210b1a981b592542154a16261528342504243514251405153415340213043103210b1a9a38782a6b1542154a162a152615283425042425140515341824121306320321086b982a6b4958694b19496549154215460545042405150412130
private theorem box8145_7_gram34_checked : box8145_7_gram34.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box8145_7_gram34_run (by decide +kernel)

private def box8145_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram33_right.bind (run row8145Orientation.signs 32 0xa970a74070a9746590544073704343829761405175418241713021304310321082a686a574652184865476548192854175418241704171302130321070a982a5746590548192a052834250424051854175418241703171302130321070a982a690548192a062a0525042829190516051405182412130321086b996b874b882a6b465819496548654925491542154504240512130))).map Grid.toRows)
private def box8145_7_gram35_run0 : Option (Grid 12) := box8145_7_gram35_run0Rows.map Grid.ofRows
private theorem box8145_7_gram35_run0_eq : (box8145_7_gram33_right.bind (run row8145Orientation.signs 32 0xa970a74070a9746590544073704343829761405175418241713021304310321082a686a574652184865476548192854175418241704171302130321070a982a5746590548192a052834250424051854175418241703171302130321070a982a690548192a062a0525042829190516051405182412130321086b996b874b882a6b465819496548654925491542154504240512130)) = box8145_7_gram35_run0 := by decide +kernel

private def box8145_7_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram35_run0.bind (run row8145Orientation.signs 32 0xa970a74070a9746590544073704343829761405175418241713021304310321082a686a574652184865476548192854175418241704171302130321070a982a5746590548192a052834250424051854175418241))).map Grid.toRows)
private def box8145_7_gram35_run32 : Option (Grid 12) := box8145_7_gram35_run32Rows.map Grid.ofRows
private theorem box8145_7_gram35_run32_eq : (box8145_7_gram35_run0.bind (run row8145Orientation.signs 32 0xa970a74070a9746590544073704343829761405175418241713021304310321082a686a574652184865476548192854175418241704171302130321070a982a5746590548192a052834250424051854175418241)) = box8145_7_gram35_run32 := by decide +kernel

private def box8145_7_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram35_run32.bind (run row8145Orientation.signs 10 0xa970a74070a97465905440737043438297614051))).map Grid.toRows)
private def box8145_7_gram35_run64 : Option (Grid 12) := box8145_7_gram35_run64Rows.map Grid.ofRows
private theorem box8145_7_gram35_run64_eq : (box8145_7_gram35_run32.bind (run row8145Orientation.signs 10 0xa970a74070a97465905440737043438297614051)) = box8145_7_gram35_run64 := by decide +kernel

private theorem box8145_7_gram35_run : box8145_7_gram33_right.bind (run row8145Orientation.signs 74 0xa970a74070a9746590544073704343829761405175418241713021304310321082a686a574652184865476548192854175418241704171302130321070a982a5746590548192a052834250424051854175418241703171302130321070a982a690548192a062a0525042829190516051405182412130321086b996b874b882a6b465819496548654925491542154504240512130) = box8145_7_gram35_run64 :=
  run_from_eq row8145Orientation.signs 32 42 0xa970a74070a9746590544073704343829761405175418241713021304310321082a686a574652184865476548192854175418241704171302130321070a982a5746590548192a052834250424051854175418241703171302130321070a982a690548192a062a0525042829190516051405182412130321086b996b874b882a6b465819496548654925491542154504240512130 box8145_7_gram35_run0_eq (run_from_eq row8145Orientation.signs 32 10 0xa970a74070a9746590544073704343829761405175418241713021304310321082a686a574652184865476548192854175418241704171302130321070a982a5746590548192a052834250424051854175418241 box8145_7_gram35_run32_eq (box8145_7_gram35_run64_eq))

def box8145_7_gram35 : Tree 12 := .close 74 0xa970a74070a9746590544073704343829761405175418241713021304310321082a686a574652184865476548192854175418241704171302130321070a982a5746590548192a052834250424051854175418241703171302130321070a982a690548192a062a0525042829190516051405182412130321086b996b874b882a6b465819496548654925491542154504240512130
private theorem box8145_7_gram35_checked : box8145_7_gram35.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box8145_7_gram35_run (by decide +kernel)

def box8145_7_gram33 : Tree 12 := .split 13 0x3240431050424051504240513210504240515042405150424051 4 5 (44346197587929) box8145_7_gram34 box8145_7_gram35
private theorem box8145_7_gram33_checked : box8145_7_gram33.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box8145_7_gram33_run box8145_7_gram33_left_eq box8145_7_gram33_right_eq box8145_7_gram34_checked box8145_7_gram35_checked

private def box8145_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram32_right.bind (run row8145Orientation.signs 19 0x6541652121303210216551646152546165212130321021545162615221303210213032102154))).map Grid.toRows)
private def box8145_7_gram36_run0 : Option (Grid 12) := box8145_7_gram36_run0Rows.map Grid.ofRows
private theorem box8145_7_gram36_run0_eq : (box8145_7_gram32_right.bind (run row8145Orientation.signs 19 0x6541652121303210216551646152546165212130321021545162615221303210213032102154)) = box8145_7_gram36_run0 := by decide +kernel

private theorem box8145_7_gram36_run : box8145_7_gram32_right.bind (run row8145Orientation.signs 19 0x6541652121303210216551646152546165212130321021545162615221303210213032102154) = box8145_7_gram36_run0 :=
  box8145_7_gram36_run0_eq

def box8145_7_gram36 : Tree 12 := .close 19 0x6541652121303210216551646152546165212130321021545162615221303210213032102154
private theorem box8145_7_gram36_checked : box8145_7_gram36.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box8145_7_gram36_run (by decide +kernel)

def box8145_7_gram32 : Tree 12 := .split 2 0xb465a265 1 5 (96117658226418) box8145_7_gram33 box8145_7_gram36
private theorem box8145_7_gram32_checked : box8145_7_gram32.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box8145_7_gram32_run box8145_7_gram32_left_eq box8145_7_gram32_right_eq box8145_7_gram33_checked box8145_7_gram36_checked

def box8145_7_gram30 : Tree 12 := .split 0 0x0 5 6 (65986119692649) box8145_7_gram31 box8145_7_gram32
private theorem box8145_7_gram30_checked : box8145_7_gram30.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box8145_7_gram30_run box8145_7_gram30_left_eq box8145_7_gram30_right_eq box8145_7_gram31_checked box8145_7_gram32_checked

private def box8145_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram29_right.bind (run row8145Orientation.signs 3 0x92548254a452))).map Grid.toRows)
private def box8145_7_gram37_run0 : Option (Grid 12) := box8145_7_gram37_run0Rows.map Grid.ofRows
private theorem box8145_7_gram37_run0_eq : (box8145_7_gram29_right.bind (run row8145Orientation.signs 3 0x92548254a452)) = box8145_7_gram37_run0 := by decide +kernel

private theorem box8145_7_gram37_run : box8145_7_gram29_right.bind (run row8145Orientation.signs 3 0x92548254a452) = box8145_7_gram37_run0 :=
  box8145_7_gram37_run0_eq

private def box8145_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram37_run0 0 0 5 6 (65986119692649) false).map Grid.toRows)
private def box8145_7_gram37_left : Option (Grid 12) := box8145_7_gram37_leftRows.map Grid.ofRows
private theorem box8145_7_gram37_left_eq : splitChild? row8145Orientation.signs box8145_7_gram37_run0 0 0 5 6 (65986119692649) false = box8145_7_gram37_left := by decide +kernel

private def box8145_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram37_run0 0 0 5 6 (65986119692649) true).map Grid.toRows)
private def box8145_7_gram37_right : Option (Grid 12) := box8145_7_gram37_rightRows.map Grid.ofRows
private theorem box8145_7_gram37_right_eq : splitChild? row8145Orientation.signs box8145_7_gram37_run0 0 0 5 6 (65986119692649) true = box8145_7_gram37_right := by decide +kernel

private def box8145_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram37_left.bind (run row8145Orientation.signs 4 0xa652a26565a2a265))).map Grid.toRows)
private def box8145_7_gram38_run0 : Option (Grid 12) := box8145_7_gram38_run0Rows.map Grid.ofRows
private theorem box8145_7_gram38_run0_eq : (box8145_7_gram37_left.bind (run row8145Orientation.signs 4 0xa652a26565a2a265)) = box8145_7_gram38_run0 := by decide +kernel

private theorem box8145_7_gram38_run : box8145_7_gram37_left.bind (run row8145Orientation.signs 4 0xa652a26565a2a265) = box8145_7_gram38_run0 :=
  box8145_7_gram38_run0_eq

def box8145_7_gram38 : Tree 12 := .close 4 0xa652a26565a2a265
private theorem box8145_7_gram38_checked : box8145_7_gram38.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box8145_7_gram38_run (by decide +kernel)

private def box8145_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram37_right.bind (run row8145Orientation.signs 5 0xa4b882a6b465a2658654))).map Grid.toRows)
private def box8145_7_gram39_run0 : Option (Grid 12) := box8145_7_gram39_run0Rows.map Grid.ofRows
private theorem box8145_7_gram39_run0_eq : (box8145_7_gram37_right.bind (run row8145Orientation.signs 5 0xa4b882a6b465a2658654)) = box8145_7_gram39_run0 := by decide +kernel

private theorem box8145_7_gram39_run : box8145_7_gram37_right.bind (run row8145Orientation.signs 5 0xa4b882a6b465a2658654) = box8145_7_gram39_run0 :=
  box8145_7_gram39_run0_eq

private def box8145_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram39_run0 0 0 1 5 (96117658226418) false).map Grid.toRows)
private def box8145_7_gram39_left : Option (Grid 12) := box8145_7_gram39_leftRows.map Grid.ofRows
private theorem box8145_7_gram39_left_eq : splitChild? row8145Orientation.signs box8145_7_gram39_run0 0 0 1 5 (96117658226418) false = box8145_7_gram39_left := by decide +kernel

private def box8145_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram39_run0 0 0 1 5 (96117658226418) true).map Grid.toRows)
private def box8145_7_gram39_right : Option (Grid 12) := box8145_7_gram39_rightRows.map Grid.ofRows
private theorem box8145_7_gram39_right_eq : splitChild? row8145Orientation.signs box8145_7_gram39_run0 0 0 1 5 (96117658226418) true = box8145_7_gram39_right := by decide +kernel

private def box8145_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram39_left.bind (run row8145Orientation.signs 32 0x21303210a152213032102184824121303210a387a18421848192834292519341824143212130431032102184819282919251402121303210218481929142829121303210216581949154))).map Grid.toRows)
private def box8145_7_gram40_run0 : Option (Grid 12) := box8145_7_gram40_run0Rows.map Grid.ofRows
private theorem box8145_7_gram40_run0_eq : (box8145_7_gram39_left.bind (run row8145Orientation.signs 32 0x21303210a152213032102184824121303210a387a18421848192834292519341824143212130431032102184819282919251402121303210218481929142829121303210216581949154)) = box8145_7_gram40_run0 := by decide +kernel

private def box8145_7_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram40_run0.bind (run row8145Orientation.signs 5 0x21303210a15221303210))).map Grid.toRows)
private def box8145_7_gram40_run32 : Option (Grid 12) := box8145_7_gram40_run32Rows.map Grid.ofRows
private theorem box8145_7_gram40_run32_eq : (box8145_7_gram40_run0.bind (run row8145Orientation.signs 5 0x21303210a15221303210)) = box8145_7_gram40_run32 := by decide +kernel

private theorem box8145_7_gram40_run : box8145_7_gram39_left.bind (run row8145Orientation.signs 37 0x21303210a152213032102184824121303210a387a18421848192834292519341824143212130431032102184819282919251402121303210218481929142829121303210216581949154) = box8145_7_gram40_run32 :=
  run_from_eq row8145Orientation.signs 32 5 0x21303210a152213032102184824121303210a387a18421848192834292519341824143212130431032102184819282919251402121303210218481929142829121303210216581949154 box8145_7_gram40_run0_eq (box8145_7_gram40_run32_eq)

private def box8145_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram40_run32 0 0 4 5 (90745389818228) false).map Grid.toRows)
private def box8145_7_gram40_left : Option (Grid 12) := box8145_7_gram40_leftRows.map Grid.ofRows
private theorem box8145_7_gram40_left_eq : splitChild? row8145Orientation.signs box8145_7_gram40_run32 0 0 4 5 (90745389818228) false = box8145_7_gram40_left := by decide +kernel

private def box8145_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram40_run32 0 0 4 5 (90745389818228) true).map Grid.toRows)
private def box8145_7_gram40_right : Option (Grid 12) := box8145_7_gram40_rightRows.map Grid.ofRows
private theorem box8145_7_gram40_right_eq : splitChild? row8145Orientation.signs box8145_7_gram40_run32 0 0 4 5 (90745389818228) true = box8145_7_gram40_right := by decide +kernel

private def box8145_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram40_left.bind (run row8145Orientation.signs 32 0xb3a8b398a39898b793a7b397a397b387938797a3a3928342932121303210938782a6218486544382a36283428541634163212130321082a6218486548192438283428291854186b982a681a69654865492549154a16261528541432121303210))).map Grid.toRows)
private def box8145_7_gram41_run0 : Option (Grid 12) := box8145_7_gram41_run0Rows.map Grid.ofRows
private theorem box8145_7_gram41_run0_eq : (box8145_7_gram40_left.bind (run row8145Orientation.signs 32 0xb3a8b398a39898b793a7b397a397b387938797a3a3928342932121303210938782a6218486544382a36283428541634163212130321082a6218486548192438283428291854186b982a681a69654865492549154a16261528541432121303210)) = box8145_7_gram41_run0 := by decide +kernel

private def box8145_7_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram41_run0.bind (run row8145Orientation.signs 16 0xb3a8b398a39898b793a7b397a397b387938797a3a39283429321213032109387))).map Grid.toRows)
private def box8145_7_gram41_run32 : Option (Grid 12) := box8145_7_gram41_run32Rows.map Grid.ofRows
private theorem box8145_7_gram41_run32_eq : (box8145_7_gram41_run0.bind (run row8145Orientation.signs 16 0xb3a8b398a39898b793a7b397a397b387938797a3a39283429321213032109387)) = box8145_7_gram41_run32 := by decide +kernel

private theorem box8145_7_gram41_run : box8145_7_gram40_left.bind (run row8145Orientation.signs 48 0xb3a8b398a39898b793a7b397a397b387938797a3a3928342932121303210938782a6218486544382a36283428541634163212130321082a6218486548192438283428291854186b982a681a69654865492549154a16261528541432121303210) = box8145_7_gram41_run32 :=
  run_from_eq row8145Orientation.signs 32 16 0xb3a8b398a39898b793a7b397a397b387938797a3a3928342932121303210938782a6218486544382a36283428541634163212130321082a6218486548192438283428291854186b982a681a69654865492549154a16261528541432121303210 box8145_7_gram41_run0_eq (box8145_7_gram41_run32_eq)

def box8145_7_gram41 : Tree 12 := .close 48 0xb3a8b398a39898b793a7b397a397b387938797a3a3928342932121303210938782a6218486544382a36283428541634163212130321082a6218486548192438283428291854186b982a681a69654865492549154a16261528541432121303210
private theorem box8145_7_gram41_checked : box8145_7_gram41.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box8145_7_gram41_run (by decide +kernel)

private def box8145_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram40_right.bind (run row8145Orientation.signs 32 0x21a5a1732173a392a362a2617261925163412130321071a9a9b8a7b897b87298a1982198938782a681a6a184b864916496548654925491546154a162a4526152834293216321432121303210))).map Grid.toRows)
private def box8145_7_gram42_run0 : Option (Grid 12) := box8145_7_gram42_run0Rows.map Grid.ofRows
private theorem box8145_7_gram42_run0_eq : (box8145_7_gram40_right.bind (run row8145Orientation.signs 32 0x21a5a1732173a392a362a2617261925163412130321071a9a9b8a7b897b87298a1982198938782a681a6a184b864916496548654925491546154a162a4526152834293216321432121303210)) = box8145_7_gram42_run0 := by decide +kernel

private def box8145_7_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram42_run0.bind (run row8145Orientation.signs 6 0x21a5a1732173a392a362a261))).map Grid.toRows)
private def box8145_7_gram42_run32 : Option (Grid 12) := box8145_7_gram42_run32Rows.map Grid.ofRows
private theorem box8145_7_gram42_run32_eq : (box8145_7_gram42_run0.bind (run row8145Orientation.signs 6 0x21a5a1732173a392a362a261)) = box8145_7_gram42_run32 := by decide +kernel

private theorem box8145_7_gram42_run : box8145_7_gram40_right.bind (run row8145Orientation.signs 38 0x21a5a1732173a392a362a2617261925163412130321071a9a9b8a7b897b87298a1982198938782a681a6a184b864916496548654925491546154a162a4526152834293216321432121303210) = box8145_7_gram42_run32 :=
  run_from_eq row8145Orientation.signs 32 6 0x21a5a1732173a392a362a2617261925163412130321071a9a9b8a7b897b87298a1982198938782a681a6a184b864916496548654925491546154a162a4526152834293216321432121303210 box8145_7_gram42_run0_eq (box8145_7_gram42_run32_eq)

def box8145_7_gram42 : Tree 12 := .close 38 0x21a5a1732173a392a362a2617261925163412130321071a9a9b8a7b897b87298a1982198938782a681a6a184b864916496548654925491546154a162a4526152834293216321432121303210
private theorem box8145_7_gram42_checked : box8145_7_gram42.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box8145_7_gram42_run (by decide +kernel)

def box8145_7_gram40 : Tree 12 := .split 37 0x21303210a152213032102184824121303210a387a18421848192834292519341824143212130431032102184819282919251402121303210218481929142829121303210216581949154 4 5 (90745389818228) box8145_7_gram41 box8145_7_gram42
private theorem box8145_7_gram40_checked : box8145_7_gram40.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram39_left = true :=
  Tree.checkToFrom_split_eq box8145_7_gram40_run box8145_7_gram40_left_eq box8145_7_gram40_right_eq box8145_7_gram41_checked box8145_7_gram42_checked

private def box8145_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram39_right.bind (run row8145Orientation.signs 5 0x81922140431091544051))).map Grid.toRows)
private def box8145_7_gram43_run0 : Option (Grid 12) := box8145_7_gram43_run0Rows.map Grid.ofRows
private theorem box8145_7_gram43_run0_eq : (box8145_7_gram39_right.bind (run row8145Orientation.signs 5 0x81922140431091544051)) = box8145_7_gram43_run0 := by decide +kernel

private theorem box8145_7_gram43_run : box8145_7_gram39_right.bind (run row8145Orientation.signs 5 0x81922140431091544051) = box8145_7_gram43_run0 :=
  box8145_7_gram43_run0_eq

private def box8145_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram43_run0 0 0 4 5 (90745389818228) false).map Grid.toRows)
private def box8145_7_gram43_left : Option (Grid 12) := box8145_7_gram43_leftRows.map Grid.ofRows
private theorem box8145_7_gram43_left_eq : splitChild? row8145Orientation.signs box8145_7_gram43_run0 0 0 4 5 (90745389818228) false = box8145_7_gram43_left := by decide +kernel

private def box8145_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram43_run0 0 0 4 5 (90745389818228) true).map Grid.toRows)
private def box8145_7_gram43_right : Option (Grid 12) := box8145_7_gram43_rightRows.map Grid.ofRows
private theorem box8145_7_gram43_right_eq : splitChild? row8145Orientation.signs box8145_7_gram43_run0 0 0 4 5 (90745389818228) true = box8145_7_gram43_right := by decide +kernel

private def box8145_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram43_left.bind (run row8145Orientation.signs 32 0x70417430713070a9a065608486549054807380924382a052504282914051854180317031652171302130321070a921849154905451626152a05283425042405143212130321082a62184819290425042829140512130321086b982a6216596548654925491542154504240515041))).map Grid.toRows)
private def box8145_7_gram44_run0 : Option (Grid 12) := box8145_7_gram44_run0Rows.map Grid.ofRows
private theorem box8145_7_gram44_run0_eq : (box8145_7_gram43_left.bind (run row8145Orientation.signs 32 0x70417430713070a9a065608486549054807380924382a052504282914051854180317031652171302130321070a921849154905451626152a05283425042405143212130321082a62184819290425042829140512130321086b982a6216596548654925491542154504240515041)) = box8145_7_gram44_run0 := by decide +kernel

private def box8145_7_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram44_run0.bind (run row8145Orientation.signs 23 0x70417430713070a9a065608486549054807380924382a052504282914051854180317031652171302130321070a9))).map Grid.toRows)
private def box8145_7_gram44_run32 : Option (Grid 12) := box8145_7_gram44_run32Rows.map Grid.ofRows
private theorem box8145_7_gram44_run32_eq : (box8145_7_gram44_run0.bind (run row8145Orientation.signs 23 0x70417430713070a9a065608486549054807380924382a052504282914051854180317031652171302130321070a9)) = box8145_7_gram44_run32 := by decide +kernel

private theorem box8145_7_gram44_run : box8145_7_gram43_left.bind (run row8145Orientation.signs 55 0x70417430713070a9a065608486549054807380924382a052504282914051854180317031652171302130321070a921849154905451626152a05283425042405143212130321082a62184819290425042829140512130321086b982a6216596548654925491542154504240515041) = box8145_7_gram44_run32 :=
  run_from_eq row8145Orientation.signs 32 23 0x70417430713070a9a065608486549054807380924382a052504282914051854180317031652171302130321070a921849154905451626152a05283425042405143212130321082a62184819290425042829140512130321086b982a6216596548654925491542154504240515041 box8145_7_gram44_run0_eq (box8145_7_gram44_run32_eq)

def box8145_7_gram44 : Tree 12 := .close 55 0x70417430713070a9a065608486549054807380924382a052504282914051854180317031652171302130321070a921849154905451626152a05283425042405143212130321082a62184819290425042829140512130321086b982a6216596548654925491542154504240515041
private theorem box8145_7_gram44_checked : box8145_7_gram44.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram43_left = true :=
  Tree.checkToFrom_close_eq box8145_7_gram44_run (by decide +kernel)

private def box8145_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram43_right.bind (run row8145Orientation.signs 32 0x635263212130321063b753b7b38721a6b385b594a18461848192a152615285428342532143212130321086b9a4b8b4a882a6b46521652184b8647564965486548254a4525341))).map Grid.toRows)
private def box8145_7_gram45_run0 : Option (Grid 12) := box8145_7_gram45_run0Rows.map Grid.ofRows
private theorem box8145_7_gram45_run0_eq : (box8145_7_gram43_right.bind (run row8145Orientation.signs 32 0x635263212130321063b753b7b38721a6b385b594a18461848192a152615285428342532143212130321086b9a4b8b4a882a6b46521652184b8647564965486548254a4525341)) = box8145_7_gram45_run0 := by decide +kernel

private def box8145_7_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram45_run0.bind (run row8145Orientation.signs 3 0x635263212130))).map Grid.toRows)
private def box8145_7_gram45_run32 : Option (Grid 12) := box8145_7_gram45_run32Rows.map Grid.ofRows
private theorem box8145_7_gram45_run32_eq : (box8145_7_gram45_run0.bind (run row8145Orientation.signs 3 0x635263212130)) = box8145_7_gram45_run32 := by decide +kernel

private theorem box8145_7_gram45_run : box8145_7_gram43_right.bind (run row8145Orientation.signs 35 0x635263212130321063b753b7b38721a6b385b594a18461848192a152615285428342532143212130321086b9a4b8b4a882a6b46521652184b8647564965486548254a4525341) = box8145_7_gram45_run32 :=
  run_from_eq row8145Orientation.signs 32 3 0x635263212130321063b753b7b38721a6b385b594a18461848192a152615285428342532143212130321086b9a4b8b4a882a6b46521652184b8647564965486548254a4525341 box8145_7_gram45_run0_eq (box8145_7_gram45_run32_eq)

def box8145_7_gram45 : Tree 12 := .close 35 0x635263212130321063b753b7b38721a6b385b594a18461848192a152615285428342532143212130321086b9a4b8b4a882a6b46521652184b8647564965486548254a4525341
private theorem box8145_7_gram45_checked : box8145_7_gram45.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram43_right = true :=
  Tree.checkToFrom_close_eq box8145_7_gram45_run (by decide +kernel)

def box8145_7_gram43 : Tree 12 := .split 5 0x81922140431091544051 4 5 (90745389818228) box8145_7_gram44 box8145_7_gram45
private theorem box8145_7_gram43_checked : box8145_7_gram43.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram39_right = true :=
  Tree.checkToFrom_split_eq box8145_7_gram43_run box8145_7_gram43_left_eq box8145_7_gram43_right_eq box8145_7_gram44_checked box8145_7_gram45_checked

def box8145_7_gram39 : Tree 12 := .split 5 0xa4b882a6b465a2658654 1 5 (96117658226418) box8145_7_gram40 box8145_7_gram43
private theorem box8145_7_gram39_checked : box8145_7_gram39.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram37_right = true :=
  Tree.checkToFrom_split_eq box8145_7_gram39_run box8145_7_gram39_left_eq box8145_7_gram39_right_eq box8145_7_gram40_checked box8145_7_gram43_checked

def box8145_7_gram37 : Tree 12 := .split 3 0x92548254a452 5 6 (65986119692649) box8145_7_gram38 box8145_7_gram39
private theorem box8145_7_gram37_checked : box8145_7_gram37.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box8145_7_gram37_run box8145_7_gram37_left_eq box8145_7_gram37_right_eq box8145_7_gram38_checked box8145_7_gram39_checked

def box8145_7_gram29 : Tree 12 := .split 0 0x0 4 5 (67545793703079) box8145_7_gram30 box8145_7_gram37
private theorem box8145_7_gram29_checked : box8145_7_gram29.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box8145_7_gram29_run box8145_7_gram29_left_eq box8145_7_gram29_right_eq box8145_7_gram30_checked box8145_7_gram37_checked

private def box8145_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram28_right.bind (run row8145Orientation.signs 1 0x5041))).map Grid.toRows)
private def box8145_7_gram46_run0 : Option (Grid 12) := box8145_7_gram46_run0Rows.map Grid.ofRows
private theorem box8145_7_gram46_run0_eq : (box8145_7_gram28_right.bind (run row8145Orientation.signs 1 0x5041)) = box8145_7_gram46_run0 := by decide +kernel

private theorem box8145_7_gram46_run : box8145_7_gram28_right.bind (run row8145Orientation.signs 1 0x5041) = box8145_7_gram46_run0 :=
  box8145_7_gram46_run0_eq

private def box8145_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram46_run0 0 0 4 5 (67545793703079) false).map Grid.toRows)
private def box8145_7_gram46_left : Option (Grid 12) := box8145_7_gram46_leftRows.map Grid.ofRows
private theorem box8145_7_gram46_left_eq : splitChild? row8145Orientation.signs box8145_7_gram46_run0 0 0 4 5 (67545793703079) false = box8145_7_gram46_left := by decide +kernel

private def box8145_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram46_run0 0 0 4 5 (67545793703079) true).map Grid.toRows)
private def box8145_7_gram46_right : Option (Grid 12) := box8145_7_gram46_rightRows.map Grid.ofRows
private theorem box8145_7_gram46_right_eq : splitChild? row8145Orientation.signs box8145_7_gram46_run0 0 0 4 5 (67545793703079) true = box8145_7_gram46_right := by decide +kernel

private def box8145_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram46_left.bind (run row8145Orientation.signs 2 0x40525041))).map Grid.toRows)
private def box8145_7_gram47_run0 : Option (Grid 12) := box8145_7_gram47_run0Rows.map Grid.ofRows
private theorem box8145_7_gram47_run0_eq : (box8145_7_gram46_left.bind (run row8145Orientation.signs 2 0x40525041)) = box8145_7_gram47_run0 := by decide +kernel

private theorem box8145_7_gram47_run : box8145_7_gram46_left.bind (run row8145Orientation.signs 2 0x40525041) = box8145_7_gram47_run0 :=
  box8145_7_gram47_run0_eq

private def box8145_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram47_run0 0 0 5 6 (65986119692649) false).map Grid.toRows)
private def box8145_7_gram47_left : Option (Grid 12) := box8145_7_gram47_leftRows.map Grid.ofRows
private theorem box8145_7_gram47_left_eq : splitChild? row8145Orientation.signs box8145_7_gram47_run0 0 0 5 6 (65986119692649) false = box8145_7_gram47_left := by decide +kernel

private def box8145_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram47_run0 0 0 5 6 (65986119692649) true).map Grid.toRows)
private def box8145_7_gram47_right : Option (Grid 12) := box8145_7_gram47_rightRows.map Grid.ofRows
private theorem box8145_7_gram47_right_eq : splitChild? row8145Orientation.signs box8145_7_gram47_run0 0 0 5 6 (65986119692649) true = box8145_7_gram47_right := by decide +kernel

private def box8145_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram47_left.bind (run row8145Orientation.signs 4 0xa652a26565a2a265))).map Grid.toRows)
private def box8145_7_gram48_run0 : Option (Grid 12) := box8145_7_gram48_run0Rows.map Grid.ofRows
private theorem box8145_7_gram48_run0_eq : (box8145_7_gram47_left.bind (run row8145Orientation.signs 4 0xa652a26565a2a265)) = box8145_7_gram48_run0 := by decide +kernel

private theorem box8145_7_gram48_run : box8145_7_gram47_left.bind (run row8145Orientation.signs 4 0xa652a26565a2a265) = box8145_7_gram48_run0 :=
  box8145_7_gram48_run0_eq

def box8145_7_gram48 : Tree 12 := .close 4 0xa652a26565a2a265
private theorem box8145_7_gram48_checked : box8145_7_gram48.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram47_left = true :=
  Tree.checkToFrom_close_eq box8145_7_gram48_run (by decide +kernel)

private theorem box8145_7_gram49_run : box8145_7_gram47_right.bind (run row8145Orientation.signs 0 0x0) = box8145_7_gram47_right :=
  run_from_zero row8145Orientation.signs 0 box8145_7_gram47_right

private def box8145_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram47_right 0 0 1 5 (169552290821989) false).map Grid.toRows)
private def box8145_7_gram49_left : Option (Grid 12) := box8145_7_gram49_leftRows.map Grid.ofRows
private theorem box8145_7_gram49_left_eq : splitChild? row8145Orientation.signs box8145_7_gram47_right 0 0 1 5 (169552290821989) false = box8145_7_gram49_left := by decide +kernel

private def box8145_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram47_right 0 0 1 5 (169552290821989) true).map Grid.toRows)
private def box8145_7_gram49_right : Option (Grid 12) := box8145_7_gram49_rightRows.map Grid.ofRows
private theorem box8145_7_gram49_right_eq : splitChild? row8145Orientation.signs box8145_7_gram47_right 0 0 1 5 (169552290821989) true = box8145_7_gram49_right := by decide +kernel

private def box8145_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram49_left.bind (run row8145Orientation.signs 8 0x50646054605240525042405150415410))).map Grid.toRows)
private def box8145_7_gram50_run0 : Option (Grid 12) := box8145_7_gram50_run0Rows.map Grid.ofRows
private theorem box8145_7_gram50_run0_eq : (box8145_7_gram49_left.bind (run row8145Orientation.signs 8 0x50646054605240525042405150415410)) = box8145_7_gram50_run0 := by decide +kernel

private theorem box8145_7_gram50_run : box8145_7_gram49_left.bind (run row8145Orientation.signs 8 0x50646054605240525042405150415410) = box8145_7_gram50_run0 :=
  box8145_7_gram50_run0_eq

def box8145_7_gram50 : Tree 12 := .close 8 0x50646054605240525042405150415410
private theorem box8145_7_gram50_checked : box8145_7_gram50.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram49_left = true :=
  Tree.checkToFrom_close_eq box8145_7_gram50_run (by decide +kernel)

private def box8145_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram49_right.bind (run row8145Orientation.signs 4 0x5042405150415410))).map Grid.toRows)
private def box8145_7_gram51_run0 : Option (Grid 12) := box8145_7_gram51_run0Rows.map Grid.ofRows
private theorem box8145_7_gram51_run0_eq : (box8145_7_gram49_right.bind (run row8145Orientation.signs 4 0x5042405150415410)) = box8145_7_gram51_run0 := by decide +kernel

private theorem box8145_7_gram51_run : box8145_7_gram49_right.bind (run row8145Orientation.signs 4 0x5042405150415410) = box8145_7_gram51_run0 :=
  box8145_7_gram51_run0_eq

def box8145_7_gram51 : Tree 12 := .close 4 0x5042405150415410
private theorem box8145_7_gram51_checked : box8145_7_gram51.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram49_right = true :=
  Tree.checkToFrom_close_eq box8145_7_gram51_run (by decide +kernel)

def box8145_7_gram49 : Tree 12 := .split 0 0x0 1 5 (169552290821989) box8145_7_gram50 box8145_7_gram51
private theorem box8145_7_gram49_checked : box8145_7_gram49.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram47_right = true :=
  Tree.checkToFrom_split_eq box8145_7_gram49_run box8145_7_gram49_left_eq box8145_7_gram49_right_eq box8145_7_gram50_checked box8145_7_gram51_checked

def box8145_7_gram47 : Tree 12 := .split 2 0x40525041 5 6 (65986119692649) box8145_7_gram48 box8145_7_gram49
private theorem box8145_7_gram47_checked : box8145_7_gram47.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box8145_7_gram47_run box8145_7_gram47_left_eq box8145_7_gram47_right_eq box8145_7_gram48_checked box8145_7_gram49_checked

private def box8145_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram46_right.bind (run row8145Orientation.signs 1 0x9254))).map Grid.toRows)
private def box8145_7_gram52_run0 : Option (Grid 12) := box8145_7_gram52_run0Rows.map Grid.ofRows
private theorem box8145_7_gram52_run0_eq : (box8145_7_gram46_right.bind (run row8145Orientation.signs 1 0x9254)) = box8145_7_gram52_run0 := by decide +kernel

private theorem box8145_7_gram52_run : box8145_7_gram46_right.bind (run row8145Orientation.signs 1 0x9254) = box8145_7_gram52_run0 :=
  box8145_7_gram52_run0_eq

private def box8145_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram52_run0 0 0 5 6 (65986119692649) false).map Grid.toRows)
private def box8145_7_gram52_left : Option (Grid 12) := box8145_7_gram52_leftRows.map Grid.ofRows
private theorem box8145_7_gram52_left_eq : splitChild? row8145Orientation.signs box8145_7_gram52_run0 0 0 5 6 (65986119692649) false = box8145_7_gram52_left := by decide +kernel

private def box8145_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram52_run0 0 0 5 6 (65986119692649) true).map Grid.toRows)
private def box8145_7_gram52_right : Option (Grid 12) := box8145_7_gram52_rightRows.map Grid.ofRows
private theorem box8145_7_gram52_right_eq : splitChild? row8145Orientation.signs box8145_7_gram52_run0 0 0 5 6 (65986119692649) true = box8145_7_gram52_right := by decide +kernel

private def box8145_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram52_left.bind (run row8145Orientation.signs 4 0xa652a26565a2a265))).map Grid.toRows)
private def box8145_7_gram53_run0 : Option (Grid 12) := box8145_7_gram53_run0Rows.map Grid.ofRows
private theorem box8145_7_gram53_run0_eq : (box8145_7_gram52_left.bind (run row8145Orientation.signs 4 0xa652a26565a2a265)) = box8145_7_gram53_run0 := by decide +kernel

private theorem box8145_7_gram53_run : box8145_7_gram52_left.bind (run row8145Orientation.signs 4 0xa652a26565a2a265) = box8145_7_gram53_run0 :=
  box8145_7_gram53_run0_eq

def box8145_7_gram53 : Tree 12 := .close 4 0xa652a26565a2a265
private theorem box8145_7_gram53_checked : box8145_7_gram53.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram52_left = true :=
  Tree.checkToFrom_close_eq box8145_7_gram53_run (by decide +kernel)

private def box8145_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram52_right.bind (run row8145Orientation.signs 5 0x74b882a6b465a2658654))).map Grid.toRows)
private def box8145_7_gram54_run0 : Option (Grid 12) := box8145_7_gram54_run0Rows.map Grid.ofRows
private theorem box8145_7_gram54_run0_eq : (box8145_7_gram52_right.bind (run row8145Orientation.signs 5 0x74b882a6b465a2658654)) = box8145_7_gram54_run0 := by decide +kernel

private theorem box8145_7_gram54_run : box8145_7_gram52_right.bind (run row8145Orientation.signs 5 0x74b882a6b465a2658654) = box8145_7_gram54_run0 :=
  box8145_7_gram54_run0_eq

private def box8145_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram54_run0 0 0 1 5 (169868133004790) false).map Grid.toRows)
private def box8145_7_gram54_left : Option (Grid 12) := box8145_7_gram54_leftRows.map Grid.ofRows
private theorem box8145_7_gram54_left_eq : splitChild? row8145Orientation.signs box8145_7_gram54_run0 0 0 1 5 (169868133004790) false = box8145_7_gram54_left := by decide +kernel

private def box8145_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram54_run0 0 0 1 5 (169868133004790) true).map Grid.toRows)
private def box8145_7_gram54_right : Option (Grid 12) := box8145_7_gram54_rightRows.map Grid.ofRows
private theorem box8145_7_gram54_right_eq : splitChild? row8145Orientation.signs box8145_7_gram54_run0 0 0 1 5 (169868133004790) true = box8145_7_gram54_right := by decide +kernel

private def box8145_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram54_left.bind (run row8145Orientation.signs 15 0x213032105042405121305042405132105042405121303210215450424051))).map Grid.toRows)
private def box8145_7_gram55_run0 : Option (Grid 12) := box8145_7_gram55_run0Rows.map Grid.ofRows
private theorem box8145_7_gram55_run0_eq : (box8145_7_gram54_left.bind (run row8145Orientation.signs 15 0x213032105042405121305042405132105042405121303210215450424051)) = box8145_7_gram55_run0 := by decide +kernel

private theorem box8145_7_gram55_run : box8145_7_gram54_left.bind (run row8145Orientation.signs 15 0x213032105042405121305042405132105042405121303210215450424051) = box8145_7_gram55_run0 :=
  box8145_7_gram55_run0_eq

private def box8145_7_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram55_run0 0 0 4 5 (90745389818228) false).map Grid.toRows)
private def box8145_7_gram55_left : Option (Grid 12) := box8145_7_gram55_leftRows.map Grid.ofRows
private theorem box8145_7_gram55_left_eq : splitChild? row8145Orientation.signs box8145_7_gram55_run0 0 0 4 5 (90745389818228) false = box8145_7_gram55_left := by decide +kernel

private def box8145_7_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram55_run0 0 0 4 5 (90745389818228) true).map Grid.toRows)
private def box8145_7_gram55_right : Option (Grid 12) := box8145_7_gram55_rightRows.map Grid.ofRows
private theorem box8145_7_gram55_right_eq : splitChild? row8145Orientation.signs box8145_7_gram55_run0 0 0 4 5 (90745389818228) true = box8145_7_gram55_right := by decide +kernel

private def box8145_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram55_left.bind (run row8145Orientation.signs 28 0x743243617241632143217230713021306310321070a990546152a05250619051605140512130632043103210915421546052504240515041))).map Grid.toRows)
private def box8145_7_gram56_run0 : Option (Grid 12) := box8145_7_gram56_run0Rows.map Grid.ofRows
private theorem box8145_7_gram56_run0_eq : (box8145_7_gram55_left.bind (run row8145Orientation.signs 28 0x743243617241632143217230713021306310321070a990546152a05250619051605140512130632043103210915421546052504240515041)) = box8145_7_gram56_run0 := by decide +kernel

private theorem box8145_7_gram56_run : box8145_7_gram55_left.bind (run row8145Orientation.signs 28 0x743243617241632143217230713021306310321070a990546152a05250619051605140512130632043103210915421546052504240515041) = box8145_7_gram56_run0 :=
  box8145_7_gram56_run0_eq

def box8145_7_gram56 : Tree 12 := .close 28 0x743243617241632143217230713021306310321070a990546152a05250619051605140512130632043103210915421546052504240515041
private theorem box8145_7_gram56_checked : box8145_7_gram56.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram55_left = true :=
  Tree.checkToFrom_close_eq box8145_7_gram56_run (by decide +kernel)

private def box8145_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram55_right.bind (run row8145Orientation.signs 32 0x1073714343828342824121304310321070a9a9b8a7b897b882a621a6a1b5b594b1946184b86498649054a1928192a152a0525042905140512130321086b996b8b4a882a62195b465b864965486549154a452904250424051))).map Grid.toRows)
private def box8145_7_gram57_run0 : Option (Grid 12) := box8145_7_gram57_run0Rows.map Grid.ofRows
private theorem box8145_7_gram57_run0_eq : (box8145_7_gram55_right.bind (run row8145Orientation.signs 32 0x1073714343828342824121304310321070a9a9b8a7b897b882a621a6a1b5b594b1946184b86498649054a1928192a152a0525042905140512130321086b996b8b4a882a62195b465b864965486549154a452904250424051)) = box8145_7_gram57_run0 := by decide +kernel

private def box8145_7_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram57_run0.bind (run row8145Orientation.signs 12 0x1073714343828342824121304310321070a9a9b8a7b897b8))).map Grid.toRows)
private def box8145_7_gram57_run32 : Option (Grid 12) := box8145_7_gram57_run32Rows.map Grid.ofRows
private theorem box8145_7_gram57_run32_eq : (box8145_7_gram57_run0.bind (run row8145Orientation.signs 12 0x1073714343828342824121304310321070a9a9b8a7b897b8)) = box8145_7_gram57_run32 := by decide +kernel

private theorem box8145_7_gram57_run : box8145_7_gram55_right.bind (run row8145Orientation.signs 44 0x1073714343828342824121304310321070a9a9b8a7b897b882a621a6a1b5b594b1946184b86498649054a1928192a152a0525042905140512130321086b996b8b4a882a62195b465b864965486549154a452904250424051) = box8145_7_gram57_run32 :=
  run_from_eq row8145Orientation.signs 32 12 0x1073714343828342824121304310321070a9a9b8a7b897b882a621a6a1b5b594b1946184b86498649054a1928192a152a0525042905140512130321086b996b8b4a882a62195b465b864965486549154a452904250424051 box8145_7_gram57_run0_eq (box8145_7_gram57_run32_eq)

def box8145_7_gram57 : Tree 12 := .close 44 0x1073714343828342824121304310321070a9a9b8a7b897b882a621a6a1b5b594b1946184b86498649054a1928192a152a0525042905140512130321086b996b8b4a882a62195b465b864965486549154a452904250424051
private theorem box8145_7_gram57_checked : box8145_7_gram57.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram55_right = true :=
  Tree.checkToFrom_close_eq box8145_7_gram57_run (by decide +kernel)

def box8145_7_gram55 : Tree 12 := .split 15 0x213032105042405121305042405132105042405121303210215450424051 4 5 (90745389818228) box8145_7_gram56 box8145_7_gram57
private theorem box8145_7_gram55_checked : box8145_7_gram55.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram54_left = true :=
  Tree.checkToFrom_split_eq box8145_7_gram55_run box8145_7_gram55_left_eq box8145_7_gram55_right_eq box8145_7_gram56_checked box8145_7_gram57_checked

private def box8145_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram54_right.bind (run row8145Orientation.signs 23 0x61306384836483929361436193416341432121306310431032106052504121306320321091542154605240515041))).map Grid.toRows)
private def box8145_7_gram58_run0 : Option (Grid 12) := box8145_7_gram58_run0Rows.map Grid.ofRows
private theorem box8145_7_gram58_run0_eq : (box8145_7_gram54_right.bind (run row8145Orientation.signs 23 0x61306384836483929361436193416341432121306310431032106052504121306320321091542154605240515041)) = box8145_7_gram58_run0 := by decide +kernel

private theorem box8145_7_gram58_run : box8145_7_gram54_right.bind (run row8145Orientation.signs 23 0x61306384836483929361436193416341432121306310431032106052504121306320321091542154605240515041) = box8145_7_gram58_run0 :=
  box8145_7_gram58_run0_eq

def box8145_7_gram58 : Tree 12 := .close 23 0x61306384836483929361436193416341432121306310431032106052504121306320321091542154605240515041
private theorem box8145_7_gram58_checked : box8145_7_gram58.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram54_right = true :=
  Tree.checkToFrom_close_eq box8145_7_gram58_run (by decide +kernel)

def box8145_7_gram54 : Tree 12 := .split 5 0x74b882a6b465a2658654 1 5 (169868133004790) box8145_7_gram55 box8145_7_gram58
private theorem box8145_7_gram54_checked : box8145_7_gram54.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram52_right = true :=
  Tree.checkToFrom_split_eq box8145_7_gram54_run box8145_7_gram54_left_eq box8145_7_gram54_right_eq box8145_7_gram55_checked box8145_7_gram58_checked

def box8145_7_gram52 : Tree 12 := .split 1 0x9254 5 6 (65986119692649) box8145_7_gram53 box8145_7_gram54
private theorem box8145_7_gram52_checked : box8145_7_gram52.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram46_right = true :=
  Tree.checkToFrom_split_eq box8145_7_gram52_run box8145_7_gram52_left_eq box8145_7_gram52_right_eq box8145_7_gram53_checked box8145_7_gram54_checked

def box8145_7_gram46 : Tree 12 := .split 1 0x5041 4 5 (67545793703079) box8145_7_gram47 box8145_7_gram52
private theorem box8145_7_gram46_checked : box8145_7_gram46.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box8145_7_gram46_run box8145_7_gram46_left_eq box8145_7_gram46_right_eq box8145_7_gram47_checked box8145_7_gram52_checked

def box8145_7_gram28 : Tree 12 := .split 0 0x0 1 5 (132992895615604) box8145_7_gram29 box8145_7_gram46
private theorem box8145_7_gram28_checked : box8145_7_gram28.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram27_left = true :=
  Tree.checkToFrom_split_eq box8145_7_gram28_run box8145_7_gram28_left_eq box8145_7_gram28_right_eq box8145_7_gram29_checked box8145_7_gram46_checked

private def box8145_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram27_right.bind (run row8145Orientation.signs 1 0x5062))).map Grid.toRows)
private def box8145_7_gram59_run0 : Option (Grid 12) := box8145_7_gram59_run0Rows.map Grid.ofRows
private theorem box8145_7_gram59_run0_eq : (box8145_7_gram27_right.bind (run row8145Orientation.signs 1 0x5062)) = box8145_7_gram59_run0 := by decide +kernel

private theorem box8145_7_gram59_run : box8145_7_gram27_right.bind (run row8145Orientation.signs 1 0x5062) = box8145_7_gram59_run0 :=
  box8145_7_gram59_run0_eq

private def box8145_7_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram59_run0 0 0 1 5 (132992895615604) false).map Grid.toRows)
private def box8145_7_gram59_left : Option (Grid 12) := box8145_7_gram59_leftRows.map Grid.ofRows
private theorem box8145_7_gram59_left_eq : splitChild? row8145Orientation.signs box8145_7_gram59_run0 0 0 1 5 (132992895615604) false = box8145_7_gram59_left := by decide +kernel

private def box8145_7_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram59_run0 0 0 1 5 (132992895615604) true).map Grid.toRows)
private def box8145_7_gram59_right : Option (Grid 12) := box8145_7_gram59_rightRows.map Grid.ofRows
private theorem box8145_7_gram59_right_eq : splitChild? row8145Orientation.signs box8145_7_gram59_run0 0 0 1 5 (132992895615604) true = box8145_7_gram59_right := by decide +kernel

private theorem box8145_7_gram60_run : box8145_7_gram59_left.bind (run row8145Orientation.signs 0 0x0) = box8145_7_gram59_left :=
  run_from_zero row8145Orientation.signs 0 box8145_7_gram59_left

private def box8145_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram59_left 0 0 4 5 (67545793703079) false).map Grid.toRows)
private def box8145_7_gram60_left : Option (Grid 12) := box8145_7_gram60_leftRows.map Grid.ofRows
private theorem box8145_7_gram60_left_eq : splitChild? row8145Orientation.signs box8145_7_gram59_left 0 0 4 5 (67545793703079) false = box8145_7_gram60_left := by decide +kernel

private def box8145_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram59_left 0 0 4 5 (67545793703079) true).map Grid.toRows)
private def box8145_7_gram60_right : Option (Grid 12) := box8145_7_gram60_rightRows.map Grid.ofRows
private theorem box8145_7_gram60_right_eq : splitChild? row8145Orientation.signs box8145_7_gram59_left 0 0 4 5 (67545793703079) true = box8145_7_gram60_right := by decide +kernel

private def box8145_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram60_left.bind (run row8145Orientation.signs 5 0x2130321096b886542154))).map Grid.toRows)
private def box8145_7_gram61_run0 : Option (Grid 12) := box8145_7_gram61_run0Rows.map Grid.ofRows
private theorem box8145_7_gram61_run0_eq : (box8145_7_gram60_left.bind (run row8145Orientation.signs 5 0x2130321096b886542154)) = box8145_7_gram61_run0 := by decide +kernel

private theorem box8145_7_gram61_run : box8145_7_gram60_left.bind (run row8145Orientation.signs 5 0x2130321096b886542154) = box8145_7_gram61_run0 :=
  box8145_7_gram61_run0_eq

private def box8145_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram61_run0 0 0 5 6 (155665156132389) false).map Grid.toRows)
private def box8145_7_gram61_left : Option (Grid 12) := box8145_7_gram61_leftRows.map Grid.ofRows
private theorem box8145_7_gram61_left_eq : splitChild? row8145Orientation.signs box8145_7_gram61_run0 0 0 5 6 (155665156132389) false = box8145_7_gram61_left := by decide +kernel

private def box8145_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram61_run0 0 0 5 6 (155665156132389) true).map Grid.toRows)
private def box8145_7_gram61_right : Option (Grid 12) := box8145_7_gram61_rightRows.map Grid.ofRows
private theorem box8145_7_gram61_right_eq : splitChild? row8145Orientation.signs box8145_7_gram61_run0 0 0 5 6 (155665156132389) true = box8145_7_gram61_right := by decide +kernel

private theorem box8145_7_gram62_run : box8145_7_gram61_left.bind (run row8145Orientation.signs 0 0x0) = box8145_7_gram61_left :=
  run_from_zero row8145Orientation.signs 0 box8145_7_gram61_left

private def box8145_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram61_left 0 0 1 5 (96117658226418) false).map Grid.toRows)
private def box8145_7_gram62_left : Option (Grid 12) := box8145_7_gram62_leftRows.map Grid.ofRows
private theorem box8145_7_gram62_left_eq : splitChild? row8145Orientation.signs box8145_7_gram61_left 0 0 1 5 (96117658226418) false = box8145_7_gram62_left := by decide +kernel

private def box8145_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram61_left 0 0 1 5 (96117658226418) true).map Grid.toRows)
private def box8145_7_gram62_right : Option (Grid 12) := box8145_7_gram62_rightRows.map Grid.ofRows
private theorem box8145_7_gram62_right_eq : splitChild? row8145Orientation.signs box8145_7_gram61_left 0 0 1 5 (96117658226418) true = box8145_7_gram62_right := by decide +kernel

private def box8145_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram62_left.bind (run row8145Orientation.signs 4 0x5162213032102165))).map Grid.toRows)
private def box8145_7_gram63_run0 : Option (Grid 12) := box8145_7_gram63_run0Rows.map Grid.ofRows
private theorem box8145_7_gram63_run0_eq : (box8145_7_gram62_left.bind (run row8145Orientation.signs 4 0x5162213032102165)) = box8145_7_gram63_run0 := by decide +kernel

private theorem box8145_7_gram63_run : box8145_7_gram62_left.bind (run row8145Orientation.signs 4 0x5162213032102165) = box8145_7_gram63_run0 :=
  box8145_7_gram63_run0_eq

def box8145_7_gram63 : Tree 12 := .close 4 0x5162213032102165
private theorem box8145_7_gram63_checked : box8145_7_gram63.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram62_left = true :=
  Tree.checkToFrom_close_eq box8145_7_gram63_run (by decide +kernel)

private def box8145_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram62_right.bind (run row8145Orientation.signs 9 0x652121303210215451626152213032102154))).map Grid.toRows)
private def box8145_7_gram64_run0 : Option (Grid 12) := box8145_7_gram64_run0Rows.map Grid.ofRows
private theorem box8145_7_gram64_run0_eq : (box8145_7_gram62_right.bind (run row8145Orientation.signs 9 0x652121303210215451626152213032102154)) = box8145_7_gram64_run0 := by decide +kernel

private theorem box8145_7_gram64_run : box8145_7_gram62_right.bind (run row8145Orientation.signs 9 0x652121303210215451626152213032102154) = box8145_7_gram64_run0 :=
  box8145_7_gram64_run0_eq

def box8145_7_gram64 : Tree 12 := .close 9 0x652121303210215451626152213032102154
private theorem box8145_7_gram64_checked : box8145_7_gram64.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram62_right = true :=
  Tree.checkToFrom_close_eq box8145_7_gram64_run (by decide +kernel)

def box8145_7_gram62 : Tree 12 := .split 0 0x0 1 5 (96117658226418) box8145_7_gram63 box8145_7_gram64
private theorem box8145_7_gram62_checked : box8145_7_gram62.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram61_left = true :=
  Tree.checkToFrom_split_eq box8145_7_gram62_run box8145_7_gram62_left_eq box8145_7_gram62_right_eq box8145_7_gram63_checked box8145_7_gram64_checked

private def box8145_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram61_right.bind (run row8145Orientation.signs 1 0x9065))).map Grid.toRows)
private def box8145_7_gram65_run0 : Option (Grid 12) := box8145_7_gram65_run0Rows.map Grid.ofRows
private theorem box8145_7_gram65_run0_eq : (box8145_7_gram61_right.bind (run row8145Orientation.signs 1 0x9065)) = box8145_7_gram65_run0 := by decide +kernel

private theorem box8145_7_gram65_run : box8145_7_gram61_right.bind (run row8145Orientation.signs 1 0x9065) = box8145_7_gram65_run0 :=
  box8145_7_gram65_run0_eq

def box8145_7_gram65 : Tree 12 := .close 1 0x9065
private theorem box8145_7_gram65_checked : box8145_7_gram65.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram61_right = true :=
  Tree.checkToFrom_close_eq box8145_7_gram65_run (by decide +kernel)

def box8145_7_gram61 : Tree 12 := .split 5 0x2130321096b886542154 5 6 (155665156132389) box8145_7_gram62 box8145_7_gram65
private theorem box8145_7_gram61_checked : box8145_7_gram61.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram60_left = true :=
  Tree.checkToFrom_split_eq box8145_7_gram61_run box8145_7_gram61_left_eq box8145_7_gram61_right_eq box8145_7_gram62_checked box8145_7_gram65_checked

private def box8145_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram60_right.bind (run row8145Orientation.signs 3 0x64b8b4658654))).map Grid.toRows)
private def box8145_7_gram66_run0 : Option (Grid 12) := box8145_7_gram66_run0Rows.map Grid.ofRows
private theorem box8145_7_gram66_run0_eq : (box8145_7_gram60_right.bind (run row8145Orientation.signs 3 0x64b8b4658654)) = box8145_7_gram66_run0 := by decide +kernel

private theorem box8145_7_gram66_run : box8145_7_gram60_right.bind (run row8145Orientation.signs 3 0x64b8b4658654) = box8145_7_gram66_run0 :=
  box8145_7_gram66_run0_eq

def box8145_7_gram66 : Tree 12 := .close 3 0x64b8b4658654
private theorem box8145_7_gram66_checked : box8145_7_gram66.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram60_right = true :=
  Tree.checkToFrom_close_eq box8145_7_gram66_run (by decide +kernel)

def box8145_7_gram60 : Tree 12 := .split 0 0x0 4 5 (67545793703079) box8145_7_gram61 box8145_7_gram66
private theorem box8145_7_gram60_checked : box8145_7_gram60.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram59_left = true :=
  Tree.checkToFrom_split_eq box8145_7_gram60_run box8145_7_gram60_left_eq box8145_7_gram60_right_eq box8145_7_gram61_checked box8145_7_gram66_checked

private theorem box8145_7_gram67_run : box8145_7_gram59_right.bind (run row8145Orientation.signs 0 0x0) = box8145_7_gram59_right :=
  run_from_zero row8145Orientation.signs 0 box8145_7_gram59_right

private def box8145_7_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram59_right 0 0 4 5 (67545793703079) false).map Grid.toRows)
private def box8145_7_gram67_left : Option (Grid 12) := box8145_7_gram67_leftRows.map Grid.ofRows
private theorem box8145_7_gram67_left_eq : splitChild? row8145Orientation.signs box8145_7_gram59_right 0 0 4 5 (67545793703079) false = box8145_7_gram67_left := by decide +kernel

private def box8145_7_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_7_gram59_right 0 0 4 5 (67545793703079) true).map Grid.toRows)
private def box8145_7_gram67_right : Option (Grid 12) := box8145_7_gram67_rightRows.map Grid.ofRows
private theorem box8145_7_gram67_right_eq : splitChild? row8145Orientation.signs box8145_7_gram59_right 0 0 4 5 (67545793703079) true = box8145_7_gram67_right := by decide +kernel

private def box8145_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram67_left.bind (run row8145Orientation.signs 6 0x541040525041541040525041))).map Grid.toRows)
private def box8145_7_gram68_run0 : Option (Grid 12) := box8145_7_gram68_run0Rows.map Grid.ofRows
private theorem box8145_7_gram68_run0_eq : (box8145_7_gram67_left.bind (run row8145Orientation.signs 6 0x541040525041541040525041)) = box8145_7_gram68_run0 := by decide +kernel

private theorem box8145_7_gram68_run : box8145_7_gram67_left.bind (run row8145Orientation.signs 6 0x541040525041541040525041) = box8145_7_gram68_run0 :=
  box8145_7_gram68_run0_eq

def box8145_7_gram68 : Tree 12 := .close 6 0x541040525041541040525041
private theorem box8145_7_gram68_checked : box8145_7_gram68.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram67_left = true :=
  Tree.checkToFrom_close_eq box8145_7_gram68_run (by decide +kernel)

private def box8145_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram67_right.bind (run row8145Orientation.signs 3 0x64b8b4658654))).map Grid.toRows)
private def box8145_7_gram69_run0 : Option (Grid 12) := box8145_7_gram69_run0Rows.map Grid.ofRows
private theorem box8145_7_gram69_run0_eq : (box8145_7_gram67_right.bind (run row8145Orientation.signs 3 0x64b8b4658654)) = box8145_7_gram69_run0 := by decide +kernel

private theorem box8145_7_gram69_run : box8145_7_gram67_right.bind (run row8145Orientation.signs 3 0x64b8b4658654) = box8145_7_gram69_run0 :=
  box8145_7_gram69_run0_eq

def box8145_7_gram69 : Tree 12 := .close 3 0x64b8b4658654
private theorem box8145_7_gram69_checked : box8145_7_gram69.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram67_right = true :=
  Tree.checkToFrom_close_eq box8145_7_gram69_run (by decide +kernel)

def box8145_7_gram67 : Tree 12 := .split 0 0x0 4 5 (67545793703079) box8145_7_gram68 box8145_7_gram69
private theorem box8145_7_gram67_checked : box8145_7_gram67.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram59_right = true :=
  Tree.checkToFrom_split_eq box8145_7_gram67_run box8145_7_gram67_left_eq box8145_7_gram67_right_eq box8145_7_gram68_checked box8145_7_gram69_checked

def box8145_7_gram59 : Tree 12 := .split 1 0x5062 1 5 (132992895615604) box8145_7_gram60 box8145_7_gram67
private theorem box8145_7_gram59_checked : box8145_7_gram59.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram27_right = true :=
  Tree.checkToFrom_split_eq box8145_7_gram59_run box8145_7_gram59_left_eq box8145_7_gram59_right_eq box8145_7_gram60_checked box8145_7_gram67_checked

def box8145_7_gram27 : Tree 12 := .split 0 0x0 5 6 (110825637912519) box8145_7_gram28 box8145_7_gram59
private theorem box8145_7_gram27_checked : box8145_7_gram27.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram26_left = true :=
  Tree.checkToFrom_split_eq box8145_7_gram27_run box8145_7_gram27_left_eq box8145_7_gram27_right_eq box8145_7_gram28_checked box8145_7_gram59_checked

private def box8145_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_7_gram26_right.bind (run row8145Orientation.signs 31 0x107371437432703243212130321072a42184819291422130321072a974a682a6928586a4726421649254a452854254b9729882a64295b4658654a2548254))).map Grid.toRows)
private def box8145_7_gram70_run0 : Option (Grid 12) := box8145_7_gram70_run0Rows.map Grid.ofRows
private theorem box8145_7_gram70_run0_eq : (box8145_7_gram26_right.bind (run row8145Orientation.signs 31 0x107371437432703243212130321072a42184819291422130321072a974a682a6928586a4726421649254a452854254b9729882a64295b4658654a2548254)) = box8145_7_gram70_run0 := by decide +kernel

private theorem box8145_7_gram70_run : box8145_7_gram26_right.bind (run row8145Orientation.signs 31 0x107371437432703243212130321072a42184819291422130321072a974a682a6928586a4726421649254a452854254b9729882a64295b4658654a2548254) = box8145_7_gram70_run0 :=
  box8145_7_gram70_run0_eq

def box8145_7_gram70 : Tree 12 := .close 31 0x107371437432703243212130321072a42184819291422130321072a974a682a6928586a4726421649254a452854254b9729882a64295b4658654a2548254
private theorem box8145_7_gram70_checked : box8145_7_gram70.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box8145_7_gram70_run (by decide +kernel)

def box8145_7_gram26 : Tree 12 := .split 0 0x0 4 5 (113944985933378) box8145_7_gram27 box8145_7_gram70
theorem box8145_7_gram26_checked : box8145_7_gram26.checkToFrom row8145Orientation.signs (fun _ => false) box8145_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box8145_7_gram26_run box8145_7_gram26_left_eq box8145_7_gram26_right_eq box8145_7_gram27_checked box8145_7_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
