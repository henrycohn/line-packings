module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram201_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_31_gram202_run0 : Option (Grid 12) := box12112_31_gram202_run0Rows.map Grid.ofRows
private theorem box12112_31_gram202_run0_eq : (box12112_31_gram201_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_31_gram202_run0 := by decide +kernel

private theorem box12112_31_gram202_run : box12112_31_gram201_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_31_gram202_run0 :=
  box12112_31_gram202_run0_eq

private def box12112_31_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram202_run0 0 0 2 8 (-153676122173987) false).map Grid.toRows)
private def box12112_31_gram202_left : Option (Grid 12) := box12112_31_gram202_leftRows.map Grid.ofRows
private theorem box12112_31_gram202_left_eq : splitChild? row12112Orientation.signs box12112_31_gram202_run0 0 0 2 8 (-153676122173987) false = box12112_31_gram202_left := by decide +kernel

private def box12112_31_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram202_run0 0 0 2 8 (-153676122173987) true).map Grid.toRows)
private def box12112_31_gram202_right : Option (Grid 12) := box12112_31_gram202_rightRows.map Grid.ofRows
private theorem box12112_31_gram202_right_eq : splitChild? row12112Orientation.signs box12112_31_gram202_run0 0 0 2 8 (-153676122173987) true = box12112_31_gram202_right := by decide +kernel

private def box12112_31_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram202_left.bind (run row12112Orientation.signs 7 0x7132728591727532928672838632))).map Grid.toRows)
private def box12112_31_gram203_run0 : Option (Grid 12) := box12112_31_gram203_run0Rows.map Grid.ofRows
private theorem box12112_31_gram203_run0_eq : (box12112_31_gram202_left.bind (run row12112Orientation.signs 7 0x7132728591727532928672838632)) = box12112_31_gram203_run0 := by decide +kernel

private theorem box12112_31_gram203_run : box12112_31_gram202_left.bind (run row12112Orientation.signs 7 0x7132728591727532928672838632) = box12112_31_gram203_run0 :=
  box12112_31_gram203_run0_eq

private def box12112_31_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram203_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram203_left : Option (Grid 12) := box12112_31_gram203_leftRows.map Grid.ofRows
private theorem box12112_31_gram203_left_eq : splitChild? row12112Orientation.signs box12112_31_gram203_run0 0 0 2 3 (36331608302049) false = box12112_31_gram203_left := by decide +kernel

private def box12112_31_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram203_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram203_right : Option (Grid 12) := box12112_31_gram203_rightRows.map Grid.ofRows
private theorem box12112_31_gram203_right_eq : splitChild? row12112Orientation.signs box12112_31_gram203_run0 0 0 2 3 (36331608302049) true = box12112_31_gram203_right := by decide +kernel

private def box12112_31_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram203_left.bind (run row12112Orientation.signs 4 0xb165728361322130))).map Grid.toRows)
private def box12112_31_gram204_run0 : Option (Grid 12) := box12112_31_gram204_run0Rows.map Grid.ofRows
private theorem box12112_31_gram204_run0_eq : (box12112_31_gram203_left.bind (run row12112Orientation.signs 4 0xb165728361322130)) = box12112_31_gram204_run0 := by decide +kernel

private theorem box12112_31_gram204_run : box12112_31_gram203_left.bind (run row12112Orientation.signs 4 0xb165728361322130) = box12112_31_gram204_run0 :=
  box12112_31_gram204_run0_eq

private def box12112_31_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram204_run0 0 0 3 6 (-18770738986534) false).map Grid.toRows)
private def box12112_31_gram204_left : Option (Grid 12) := box12112_31_gram204_leftRows.map Grid.ofRows
private theorem box12112_31_gram204_left_eq : splitChild? row12112Orientation.signs box12112_31_gram204_run0 0 0 3 6 (-18770738986534) false = box12112_31_gram204_left := by decide +kernel

private def box12112_31_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram204_run0 0 0 3 6 (-18770738986534) true).map Grid.toRows)
private def box12112_31_gram204_right : Option (Grid 12) := box12112_31_gram204_rightRows.map Grid.ofRows
private theorem box12112_31_gram204_right_eq : splitChild? row12112Orientation.signs box12112_31_gram204_run0 0 0 3 6 (-18770738986534) true = box12112_31_gram204_right := by decide +kernel

private def box12112_31_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram204_left.bind (run row12112Orientation.signs 6 0x713250628632653261326032))).map Grid.toRows)
private def box12112_31_gram205_run0 : Option (Grid 12) := box12112_31_gram205_run0Rows.map Grid.ofRows
private theorem box12112_31_gram205_run0_eq : (box12112_31_gram204_left.bind (run row12112Orientation.signs 6 0x713250628632653261326032)) = box12112_31_gram205_run0 := by decide +kernel

private theorem box12112_31_gram205_run : box12112_31_gram204_left.bind (run row12112Orientation.signs 6 0x713250628632653261326032) = box12112_31_gram205_run0 :=
  box12112_31_gram205_run0_eq

private def box12112_31_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram205_run0 0 0 2 8 (-159278395721532) false).map Grid.toRows)
private def box12112_31_gram205_left : Option (Grid 12) := box12112_31_gram205_leftRows.map Grid.ofRows
private theorem box12112_31_gram205_left_eq : splitChild? row12112Orientation.signs box12112_31_gram205_run0 0 0 2 8 (-159278395721532) false = box12112_31_gram205_left := by decide +kernel

private def box12112_31_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram205_run0 0 0 2 8 (-159278395721532) true).map Grid.toRows)
private def box12112_31_gram205_right : Option (Grid 12) := box12112_31_gram205_rightRows.map Grid.ofRows
private theorem box12112_31_gram205_right_eq : splitChild? row12112Orientation.signs box12112_31_gram205_run0 0 0 2 8 (-159278395721532) true = box12112_31_gram205_right := by decide +kernel

private def box12112_31_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram205_left.bind (run row12112Orientation.signs 32 0x9174916464a37163a653a64374a243a2a372a73276b1a3214321b1a461a4a16464a34263b163a163a653a253a3724372a742a342743264324271432174baa194a9844263a253b43264324231a721a321432184904398b38793659065a194a984b2634263a2539582a172b8626432408192719071a3414231a7214321849042804398b3874296936590659783b26381639582b372a1729172b862b1326481408192719071a7218490a3b761979286b376a2857285a8759365906597838673b263816395827582b372a17291727632713270324081927190714051a72161979286b376a285728593659065a1948673b2638163516395827582b372917276326532713270328491927161979286917672857683758372838163538250828652863281328032))).map Grid.toRows)
private def box12112_31_gram206_run0 : Option (Grid 12) := box12112_31_gram206_run0Rows.map Grid.ofRows
private theorem box12112_31_gram206_run0_eq : (box12112_31_gram205_left.bind (run row12112Orientation.signs 32 0x9174916464a37163a653a64374a243a2a372a73276b1a3214321b1a461a4a16464a34263b163a163a653a253a3724372a742a342743264324271432174baa194a9844263a253b43264324231a721a321432184904398b38793659065a194a984b2634263a2539582a172b8626432408192719071a3414231a7214321849042804398b3874296936590659783b26381639582b372a1729172b862b1326481408192719071a7218490a3b761979286b376a2857285a8759365906597838673b263816395827582b372a17291727632713270324081927190714051a72161979286b376a285728593659065a1948673b2638163516395827582b372917276326532713270328491927161979286917672857683758372838163538250828652863281328032)) = box12112_31_gram206_run0 := by decide +kernel

private def box12112_31_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram206_run0.bind (run row12112Orientation.signs 32 0x9174916464a37163a653a64374a243a2a372a73276b1a3214321b1a461a4a16464a34263b163a163a653a253a3724372a742a342743264324271432174baa194a9844263a253b43264324231a721a321432184904398b38793659065a194a984b2634263a2539582a172b8626432408192719071a3414231a7214321849042804398b3874296936590659783b26381639582b372a1729172b862b1326481408192719071a7218490a3b761979286b376a2857285a8759365906597838673b263816395827582b372a17291727632713270324081927190714051a72161979286b376a285))).map Grid.toRows)
private def box12112_31_gram206_run32 : Option (Grid 12) := box12112_31_gram206_run32Rows.map Grid.ofRows
private theorem box12112_31_gram206_run32_eq : (box12112_31_gram206_run0.bind (run row12112Orientation.signs 32 0x9174916464a37163a653a64374a243a2a372a73276b1a3214321b1a461a4a16464a34263b163a163a653a253a3724372a742a342743264324271432174baa194a9844263a253b43264324231a721a321432184904398b38793659065a194a984b2634263a2539582a172b8626432408192719071a3414231a7214321849042804398b3874296936590659783b26381639582b372a1729172b862b1326481408192719071a7218490a3b761979286b376a2857285a8759365906597838673b263816395827582b372a17291727632713270324081927190714051a72161979286b376a285)) = box12112_31_gram206_run32 := by decide +kernel

private def box12112_31_gram206_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram206_run32.bind (run row12112Orientation.signs 32 0x9174916464a37163a653a64374a243a2a372a73276b1a3214321b1a461a4a16464a34263b163a163a653a253a3724372a742a342743264324271432174baa194a9844263a253b43264324231a721a321432184904398b38793659065a194a984b2634263a2539582a172b8626432408192719071a3414231a7214321849042804398b3874296936590659783b26381639582b372a1729172b862b1326481408192719071))).map Grid.toRows)
private def box12112_31_gram206_run64 : Option (Grid 12) := box12112_31_gram206_run64Rows.map Grid.ofRows
private theorem box12112_31_gram206_run64_eq : (box12112_31_gram206_run32.bind (run row12112Orientation.signs 32 0x9174916464a37163a653a64374a243a2a372a73276b1a3214321b1a461a4a16464a34263b163a163a653a253a3724372a742a342743264324271432174baa194a9844263a253b43264324231a721a321432184904398b38793659065a194a984b2634263a2539582a172b8626432408192719071a3414231a7214321849042804398b3874296936590659783b26381639582b372a1729172b862b1326481408192719071)) = box12112_31_gram206_run64 := by decide +kernel

private def box12112_31_gram206_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram206_run64.bind (run row12112Orientation.signs 32 0x9174916464a37163a653a64374a243a2a372a73276b1a3214321b1a461a4a16464a34263b163a163a653a253a3724372a742a342743264324271432174baa194a9844263a253b43264324231a721a321432184904398b38793659065a194a984b2634263))).map Grid.toRows)
private def box12112_31_gram206_run96 : Option (Grid 12) := box12112_31_gram206_run96Rows.map Grid.ofRows
private theorem box12112_31_gram206_run96_eq : (box12112_31_gram206_run64.bind (run row12112Orientation.signs 32 0x9174916464a37163a653a64374a243a2a372a73276b1a3214321b1a461a4a16464a34263b163a163a653a253a3724372a742a342743264324271432174baa194a9844263a253b43264324231a721a321432184904398b38793659065a194a984b2634263)) = box12112_31_gram206_run96 := by decide +kernel

private def box12112_31_gram206_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram206_run96.bind (run row12112Orientation.signs 18 0x9174916464a37163a653a64374a243a2a372a73276b1a3214321b1a461a4a16464a34263))).map Grid.toRows)
private def box12112_31_gram206_run128 : Option (Grid 12) := box12112_31_gram206_run128Rows.map Grid.ofRows
private theorem box12112_31_gram206_run128_eq : (box12112_31_gram206_run96.bind (run row12112Orientation.signs 18 0x9174916464a37163a653a64374a243a2a372a73276b1a3214321b1a461a4a16464a34263)) = box12112_31_gram206_run128 := by decide +kernel

private theorem box12112_31_gram206_run : box12112_31_gram205_left.bind (run row12112Orientation.signs 146 0x9174916464a37163a653a64374a243a2a372a73276b1a3214321b1a461a4a16464a34263b163a163a653a253a3724372a742a342743264324271432174baa194a9844263a253b43264324231a721a321432184904398b38793659065a194a984b2634263a2539582a172b8626432408192719071a3414231a7214321849042804398b3874296936590659783b26381639582b372a1729172b862b1326481408192719071a7218490a3b761979286b376a2857285a8759365906597838673b263816395827582b372a17291727632713270324081927190714051a72161979286b376a285728593659065a1948673b2638163516395827582b372917276326532713270328491927161979286917672857683758372838163538250828652863281328032) = box12112_31_gram206_run128 :=
  run_from_eq row12112Orientation.signs 32 114 0x9174916464a37163a653a64374a243a2a372a73276b1a3214321b1a461a4a16464a34263b163a163a653a253a3724372a742a342743264324271432174baa194a9844263a253b43264324231a721a321432184904398b38793659065a194a984b2634263a2539582a172b8626432408192719071a3414231a7214321849042804398b3874296936590659783b26381639582b372a1729172b862b1326481408192719071a7218490a3b761979286b376a2857285a8759365906597838673b263816395827582b372a17291727632713270324081927190714051a72161979286b376a285728593659065a1948673b2638163516395827582b372917276326532713270328491927161979286917672857683758372838163538250828652863281328032 box12112_31_gram206_run0_eq (run_from_eq row12112Orientation.signs 32 82 0x9174916464a37163a653a64374a243a2a372a73276b1a3214321b1a461a4a16464a34263b163a163a653a253a3724372a742a342743264324271432174baa194a9844263a253b43264324231a721a321432184904398b38793659065a194a984b2634263a2539582a172b8626432408192719071a3414231a7214321849042804398b3874296936590659783b26381639582b372a1729172b862b1326481408192719071a7218490a3b761979286b376a2857285a8759365906597838673b263816395827582b372a17291727632713270324081927190714051a72161979286b376a285 box12112_31_gram206_run32_eq (run_from_eq row12112Orientation.signs 32 50 0x9174916464a37163a653a64374a243a2a372a73276b1a3214321b1a461a4a16464a34263b163a163a653a253a3724372a742a342743264324271432174baa194a9844263a253b43264324231a721a321432184904398b38793659065a194a984b2634263a2539582a172b8626432408192719071a3414231a7214321849042804398b3874296936590659783b26381639582b372a1729172b862b1326481408192719071 box12112_31_gram206_run64_eq (run_from_eq row12112Orientation.signs 32 18 0x9174916464a37163a653a64374a243a2a372a73276b1a3214321b1a461a4a16464a34263b163a163a653a253a3724372a742a342743264324271432174baa194a9844263a253b43264324231a721a321432184904398b38793659065a194a984b2634263 box12112_31_gram206_run96_eq (box12112_31_gram206_run128_eq))))

def box12112_31_gram206 : Tree 12 := .close 146 0x9174916464a37163a653a64374a243a2a372a73276b1a3214321b1a461a4a16464a34263b163a163a653a253a3724372a742a342743264324271432174baa194a9844263a253b43264324231a721a321432184904398b38793659065a194a984b2634263a2539582a172b8626432408192719071a3414231a7214321849042804398b3874296936590659783b26381639582b372a1729172b862b1326481408192719071a7218490a3b761979286b376a2857285a8759365906597838673b263816395827582b372a17291727632713270324081927190714051a72161979286b376a285728593659065a1948673b2638163516395827582b372917276326532713270328491927161979286917672857683758372838163538250828652863281328032
private theorem box12112_31_gram206_checked : box12112_31_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram205_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram206_run (by decide +kernel)

private def box12112_31_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram205_right.bind (run row12112Orientation.signs 8 0xb376a194917276329286a28572858652))).map Grid.toRows)
private def box12112_31_gram207_run0 : Option (Grid 12) := box12112_31_gram207_run0Rows.map Grid.ofRows
private theorem box12112_31_gram207_run0_eq : (box12112_31_gram205_right.bind (run row12112Orientation.signs 8 0xb376a194917276329286a28572858652)) = box12112_31_gram207_run0 := by decide +kernel

private theorem box12112_31_gram207_run : box12112_31_gram205_right.bind (run row12112Orientation.signs 8 0xb376a194917276329286a28572858652) = box12112_31_gram207_run0 :=
  box12112_31_gram207_run0_eq

private def box12112_31_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram207_run0 0 0 2 3 (33378856215019) false).map Grid.toRows)
private def box12112_31_gram207_left : Option (Grid 12) := box12112_31_gram207_leftRows.map Grid.ofRows
private theorem box12112_31_gram207_left_eq : splitChild? row12112Orientation.signs box12112_31_gram207_run0 0 0 2 3 (33378856215019) false = box12112_31_gram207_left := by decide +kernel

private def box12112_31_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram207_run0 0 0 2 3 (33378856215019) true).map Grid.toRows)
private def box12112_31_gram207_right : Option (Grid 12) := box12112_31_gram207_rightRows.map Grid.ofRows
private theorem box12112_31_gram207_right_eq : splitChild? row12112Orientation.signs box12112_31_gram207_run0 0 0 2 3 (33378856215019) true = box12112_31_gram207_right := by decide +kernel

private def box12112_31_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram207_left.bind (run row12112Orientation.signs 25 0x51baa1b8a8b5b1a5b563b163b872b372b172b863b2635163b37281325132b27676837283b263816353828632653261322130))).map Grid.toRows)
private def box12112_31_gram208_run0 : Option (Grid 12) := box12112_31_gram208_run0Rows.map Grid.ofRows
private theorem box12112_31_gram208_run0_eq : (box12112_31_gram207_left.bind (run row12112Orientation.signs 25 0x51baa1b8a8b5b1a5b563b163b872b372b172b863b2635163b37281325132b27676837283b263816353828632653261322130)) = box12112_31_gram208_run0 := by decide +kernel

private theorem box12112_31_gram208_run : box12112_31_gram207_left.bind (run row12112Orientation.signs 25 0x51baa1b8a8b5b1a5b563b163b872b372b172b863b2635163b37281325132b27676837283b263816353828632653261322130) = box12112_31_gram208_run0 :=
  box12112_31_gram208_run0_eq

def box12112_31_gram208 : Tree 12 := .close 25 0x51baa1b8a8b5b1a5b563b163b872b372b172b863b2635163b37281325132b27676837283b263816353828632653261322130
private theorem box12112_31_gram208_checked : box12112_31_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram207_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram208_run (by decide +kernel)

private def box12112_31_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram207_right.bind (run row12112Orientation.signs 32 0x703171baa1b7b1a4a164b163a163a653a372b4327032648142814361a251a32184904210a3b7b376b372a172906276326532b132713251328491439170814081a37192719071a251a72181969286b3769065768372839183b263516370635382b37293628632813271326132513292712130))).map Grid.toRows)
private def box12112_31_gram209_run0 : Option (Grid 12) := box12112_31_gram209_run0Rows.map Grid.ofRows
private theorem box12112_31_gram209_run0_eq : (box12112_31_gram207_right.bind (run row12112Orientation.signs 32 0x703171baa1b7b1a4a164b163a163a653a372b4327032648142814361a251a32184904210a3b7b376b372a172906276326532b132713251328491439170814081a37192719071a251a72181969286b3769065768372839183b263516370635382b37293628632813271326132513292712130)) = box12112_31_gram209_run0 := by decide +kernel

private def box12112_31_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram209_run0.bind (run row12112Orientation.signs 25 0x703171baa1b7b1a4a164b163a163a653a372b4327032648142814361a251a32184904210a3b7b376b372a172906276326532))).map Grid.toRows)
private def box12112_31_gram209_run32 : Option (Grid 12) := box12112_31_gram209_run32Rows.map Grid.ofRows
private theorem box12112_31_gram209_run32_eq : (box12112_31_gram209_run0.bind (run row12112Orientation.signs 25 0x703171baa1b7b1a4a164b163a163a653a372b4327032648142814361a251a32184904210a3b7b376b372a172906276326532)) = box12112_31_gram209_run32 := by decide +kernel

private theorem box12112_31_gram209_run : box12112_31_gram207_right.bind (run row12112Orientation.signs 57 0x703171baa1b7b1a4a164b163a163a653a372b4327032648142814361a251a32184904210a3b7b376b372a172906276326532b132713251328491439170814081a37192719071a251a72181969286b3769065768372839183b263516370635382b37293628632813271326132513292712130) = box12112_31_gram209_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0x703171baa1b7b1a4a164b163a163a653a372b4327032648142814361a251a32184904210a3b7b376b372a172906276326532b132713251328491439170814081a37192719071a251a72181969286b3769065768372839183b263516370635382b37293628632813271326132513292712130 box12112_31_gram209_run0_eq (box12112_31_gram209_run32_eq)

def box12112_31_gram209 : Tree 12 := .close 57 0x703171baa1b7b1a4a164b163a163a653a372b4327032648142814361a251a32184904210a3b7b376b372a172906276326532b132713251328491439170814081a37192719071a251a72181969286b3769065768372839183b263516370635382b37293628632813271326132513292712130
private theorem box12112_31_gram209_checked : box12112_31_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram207_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram209_run (by decide +kernel)

def box12112_31_gram207 : Tree 12 := .split 8 0xb376a194917276329286a28572858652 2 3 (33378856215019) box12112_31_gram208 box12112_31_gram209
private theorem box12112_31_gram207_checked : box12112_31_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram205_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram207_run box12112_31_gram207_left_eq box12112_31_gram207_right_eq box12112_31_gram208_checked box12112_31_gram209_checked

def box12112_31_gram205 : Tree 12 := .split 6 0x713250628632653261326032 2 8 (-159278395721532) box12112_31_gram206 box12112_31_gram207
private theorem box12112_31_gram205_checked : box12112_31_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram204_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram205_run box12112_31_gram205_left_eq box12112_31_gram205_right_eq box12112_31_gram206_checked box12112_31_gram207_checked

private def box12112_31_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram204_right.bind (run row12112Orientation.signs 6 0xb37650627632653261326032))).map Grid.toRows)
private def box12112_31_gram210_run0 : Option (Grid 12) := box12112_31_gram210_run0Rows.map Grid.ofRows
private theorem box12112_31_gram210_run0_eq : (box12112_31_gram204_right.bind (run row12112Orientation.signs 6 0xb37650627632653261326032)) = box12112_31_gram210_run0 := by decide +kernel

private theorem box12112_31_gram210_run : box12112_31_gram204_right.bind (run row12112Orientation.signs 6 0xb37650627632653261326032) = box12112_31_gram210_run0 :=
  box12112_31_gram210_run0_eq

private def box12112_31_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram210_run0 0 0 2 8 (-159278395721532) false).map Grid.toRows)
private def box12112_31_gram210_left : Option (Grid 12) := box12112_31_gram210_leftRows.map Grid.ofRows
private theorem box12112_31_gram210_left_eq : splitChild? row12112Orientation.signs box12112_31_gram210_run0 0 0 2 8 (-159278395721532) false = box12112_31_gram210_left := by decide +kernel

private def box12112_31_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram210_run0 0 0 2 8 (-159278395721532) true).map Grid.toRows)
private def box12112_31_gram210_right : Option (Grid 12) := box12112_31_gram210_rightRows.map Grid.ofRows
private theorem box12112_31_gram210_right_eq : splitChild? row12112Orientation.signs box12112_31_gram210_run0 0 0 2 8 (-159278395721532) true = box12112_31_gram210_right := by decide +kernel

private def box12112_31_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram210_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3a372a251a941a721a321a150a31051bab1a5a285a194b563b372b132a941a150a0b8a3b7a8b5b563b263b063b872b37291729271a051b263b372b263b372a0b7b263b063b372a721b263b372b263b082b372b263b372b263b37292867285a1948673b8637563b26351637632653271327032b376917672857683758372835382508286328032))).map Grid.toRows)
private def box12112_31_gram211_run0 : Option (Grid 12) := box12112_31_gram211_run0Rows.map Grid.ofRows
private theorem box12112_31_gram211_run0_eq : (box12112_31_gram210_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3a372a251a941a721a321a150a31051bab1a5a285a194b563b372b132a941a150a0b8a3b7a8b5b563b263b063b872b37291729271a051b263b372b263b372a0b7b263b063b372a721b263b372b263b082b372b263b372b263b37292867285a1948673b8637563b26351637632653271327032b376917672857683758372835382508286328032)) = box12112_31_gram211_run0 := by decide +kernel

private def box12112_31_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram211_run0.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3a372a251a941a721a321a150a31051bab1a5a285a194b563b372b132a941a150a0b8a3b7a8b5b563b263b063b872b37291729271a051b263b372b263b372a0b7b263b063b372))).map Grid.toRows)
private def box12112_31_gram211_run32 : Option (Grid 12) := box12112_31_gram211_run32Rows.map Grid.ofRows
private theorem box12112_31_gram211_run32_eq : (box12112_31_gram211_run0.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3a372a251a941a721a321a150a31051bab1a5a285a194b563b372b132a941a150a0b8a3b7a8b5b563b263b063b872b37291729271a051b263b372b263b372a0b7b263b063b372)) = box12112_31_gram211_run32 := by decide +kernel

private def box12112_31_gram211_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram211_run32.bind (run row12112Orientation.signs 6 0xb1a5a194b5a3a372a251a941))).map Grid.toRows)
private def box12112_31_gram211_run64 : Option (Grid 12) := box12112_31_gram211_run64Rows.map Grid.ofRows
private theorem box12112_31_gram211_run64_eq : (box12112_31_gram211_run32.bind (run row12112Orientation.signs 6 0xb1a5a194b5a3a372a251a941)) = box12112_31_gram211_run64 := by decide +kernel

private theorem box12112_31_gram211_run : box12112_31_gram210_left.bind (run row12112Orientation.signs 70 0xb1a5a194b5a3a372a251a941a721a321a150a31051bab1a5a285a194b563b372b132a941a150a0b8a3b7a8b5b563b263b063b872b37291729271a051b263b372b263b372a0b7b263b063b372a721b263b372b263b082b372b263b372b263b37292867285a1948673b8637563b26351637632653271327032b376917672857683758372835382508286328032) = box12112_31_gram211_run64 :=
  run_from_eq row12112Orientation.signs 32 38 0xb1a5a194b5a3a372a251a941a721a321a150a31051bab1a5a285a194b563b372b132a941a150a0b8a3b7a8b5b563b263b063b872b37291729271a051b263b372b263b372a0b7b263b063b372a721b263b372b263b082b372b263b372b263b37292867285a1948673b8637563b26351637632653271327032b376917672857683758372835382508286328032 box12112_31_gram211_run0_eq (run_from_eq row12112Orientation.signs 32 6 0xb1a5a194b5a3a372a251a941a721a321a150a31051bab1a5a285a194b563b372b132a941a150a0b8a3b7a8b5b563b263b063b872b37291729271a051b263b372b263b372a0b7b263b063b372 box12112_31_gram211_run32_eq (box12112_31_gram211_run64_eq))

def box12112_31_gram211 : Tree 12 := .close 70 0xb1a5a194b5a3a372a251a941a721a321a150a31051bab1a5a285a194b563b372b132a941a150a0b8a3b7a8b5b563b263b063b872b37291729271a051b263b372b263b372a0b7b263b063b372a721b263b372b263b082b372b263b372b263b37292867285a1948673b8637563b26351637632653271327032b376917672857683758372835382508286328032
private theorem box12112_31_gram211_checked : box12112_31_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram210_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram211_run (by decide +kernel)

private def box12112_31_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram210_right.bind (run row12112Orientation.signs 31 0xa3b7b263b372b263b372b263b372b263b372b263b372b263b372b863b263b372b263b372a051a194b263917271329286a285728551637582538250828652))).map Grid.toRows)
private def box12112_31_gram212_run0 : Option (Grid 12) := box12112_31_gram212_run0Rows.map Grid.ofRows
private theorem box12112_31_gram212_run0_eq : (box12112_31_gram210_right.bind (run row12112Orientation.signs 31 0xa3b7b263b372b263b372b263b372b263b372b263b372b263b372b863b263b372b263b372a051a194b263917271329286a285728551637582538250828652)) = box12112_31_gram212_run0 := by decide +kernel

private theorem box12112_31_gram212_run : box12112_31_gram210_right.bind (run row12112Orientation.signs 31 0xa3b7b263b372b263b372b263b372b263b372b263b372b263b372b863b263b372b263b372a051a194b263917271329286a285728551637582538250828652) = box12112_31_gram212_run0 :=
  box12112_31_gram212_run0_eq

private def box12112_31_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram212_run0 0 0 2 3 (33378856215019) false).map Grid.toRows)
private def box12112_31_gram212_left : Option (Grid 12) := box12112_31_gram212_leftRows.map Grid.ofRows
private theorem box12112_31_gram212_left_eq : splitChild? row12112Orientation.signs box12112_31_gram212_run0 0 0 2 3 (33378856215019) false = box12112_31_gram212_left := by decide +kernel

private def box12112_31_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram212_run0 0 0 2 3 (33378856215019) true).map Grid.toRows)
private def box12112_31_gram212_right : Option (Grid 12) := box12112_31_gram212_rightRows.map Grid.ofRows
private theorem box12112_31_gram212_right_eq : splitChild? row12112Orientation.signs box12112_31_gram212_run0 0 0 2 3 (33378856215019) true = box12112_31_gram212_right := by decide +kernel

private def box12112_31_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram212_left.bind (run row12112Orientation.signs 14 0x51baa1b8a8b5b1a5b563b1635163b872b372b1726532728381635382))).map Grid.toRows)
private def box12112_31_gram213_run0 : Option (Grid 12) := box12112_31_gram213_run0Rows.map Grid.ofRows
private theorem box12112_31_gram213_run0_eq : (box12112_31_gram212_left.bind (run row12112Orientation.signs 14 0x51baa1b8a8b5b1a5b563b1635163b872b372b1726532728381635382)) = box12112_31_gram213_run0 := by decide +kernel

private theorem box12112_31_gram213_run : box12112_31_gram212_left.bind (run row12112Orientation.signs 14 0x51baa1b8a8b5b1a5b563b1635163b872b372b1726532728381635382) = box12112_31_gram213_run0 :=
  box12112_31_gram213_run0_eq

def box12112_31_gram213 : Tree 12 := .close 14 0x51baa1b8a8b5b1a5b563b1635163b872b372b1726532728381635382
private theorem box12112_31_gram213_checked : box12112_31_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram212_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram213_run (by decide +kernel)

private def box12112_31_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram212_right.bind (run row12112Orientation.signs 32 0xb1a4a194a163a653a372b432a6b14391a2514251a941a321a150a310421051baa0b8a3b7a0b7a8b5b1a5a19472839183b5635163b0637063a6535382b372a17293625062a352b8326532b1328132713261325132803260329271a7212130))).map Grid.toRows)
private def box12112_31_gram214_run0 : Option (Grid 12) := box12112_31_gram214_run0Rows.map Grid.ofRows
private theorem box12112_31_gram214_run0_eq : (box12112_31_gram212_right.bind (run row12112Orientation.signs 32 0xb1a4a194a163a653a372b432a6b14391a2514251a941a321a150a310421051baa0b8a3b7a0b7a8b5b1a5a19472839183b5635163b0637063a6535382b372a17293625062a352b8326532b1328132713261325132803260329271a7212130)) = box12112_31_gram214_run0 := by decide +kernel

private def box12112_31_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram214_run0.bind (run row12112Orientation.signs 15 0xb1a4a194a163a653a372b432a6b14391a2514251a941a321a150a3104210))).map Grid.toRows)
private def box12112_31_gram214_run32 : Option (Grid 12) := box12112_31_gram214_run32Rows.map Grid.ofRows
private theorem box12112_31_gram214_run32_eq : (box12112_31_gram214_run0.bind (run row12112Orientation.signs 15 0xb1a4a194a163a653a372b432a6b14391a2514251a941a321a150a3104210)) = box12112_31_gram214_run32 := by decide +kernel

private theorem box12112_31_gram214_run : box12112_31_gram212_right.bind (run row12112Orientation.signs 47 0xb1a4a194a163a653a372b432a6b14391a2514251a941a321a150a310421051baa0b8a3b7a0b7a8b5b1a5a19472839183b5635163b0637063a6535382b372a17293625062a352b8326532b1328132713261325132803260329271a7212130) = box12112_31_gram214_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb1a4a194a163a653a372b432a6b14391a2514251a941a321a150a310421051baa0b8a3b7a0b7a8b5b1a5a19472839183b5635163b0637063a6535382b372a17293625062a352b8326532b1328132713261325132803260329271a7212130 box12112_31_gram214_run0_eq (box12112_31_gram214_run32_eq)

def box12112_31_gram214 : Tree 12 := .close 47 0xb1a4a194a163a653a372b432a6b14391a2514251a941a321a150a310421051baa0b8a3b7a0b7a8b5b1a5a19472839183b5635163b0637063a6535382b372a17293625062a352b8326532b1328132713261325132803260329271a7212130
private theorem box12112_31_gram214_checked : box12112_31_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram212_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram214_run (by decide +kernel)

def box12112_31_gram212 : Tree 12 := .split 31 0xa3b7b263b372b263b372b263b372b263b372b263b372b263b372b863b263b372b263b372a051a194b263917271329286a285728551637582538250828652 2 3 (33378856215019) box12112_31_gram213 box12112_31_gram214
private theorem box12112_31_gram212_checked : box12112_31_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram210_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram212_run box12112_31_gram212_left_eq box12112_31_gram212_right_eq box12112_31_gram213_checked box12112_31_gram214_checked

def box12112_31_gram210 : Tree 12 := .split 6 0xb37650627632653261326032 2 8 (-159278395721532) box12112_31_gram211 box12112_31_gram212
private theorem box12112_31_gram210_checked : box12112_31_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram204_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram210_run box12112_31_gram210_left_eq box12112_31_gram210_right_eq box12112_31_gram211_checked box12112_31_gram212_checked

def box12112_31_gram204 : Tree 12 := .split 4 0xb165728361322130 3 6 (-18770738986534) box12112_31_gram205 box12112_31_gram210
private theorem box12112_31_gram204_checked : box12112_31_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram203_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram204_run box12112_31_gram204_left_eq box12112_31_gram204_right_eq box12112_31_gram205_checked box12112_31_gram210_checked

private def box12112_31_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram203_right.bind (run row12112Orientation.signs 16 0x6194648186216198819686918491619881969183936286328132613292712130))).map Grid.toRows)
private def box12112_31_gram215_run0 : Option (Grid 12) := box12112_31_gram215_run0Rows.map Grid.ofRows
private theorem box12112_31_gram215_run0_eq : (box12112_31_gram203_right.bind (run row12112Orientation.signs 16 0x6194648186216198819686918491619881969183936286328132613292712130)) = box12112_31_gram215_run0 := by decide +kernel

private theorem box12112_31_gram215_run : box12112_31_gram203_right.bind (run row12112Orientation.signs 16 0x6194648186216198819686918491619881969183936286328132613292712130) = box12112_31_gram215_run0 :=
  box12112_31_gram215_run0_eq

def box12112_31_gram215 : Tree 12 := .close 16 0x6194648186216198819686918491619881969183936286328132613292712130
private theorem box12112_31_gram215_checked : box12112_31_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram203_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram215_run (by decide +kernel)

def box12112_31_gram203 : Tree 12 := .split 7 0x7132728591727532928672838632 2 3 (36331608302049) box12112_31_gram204 box12112_31_gram215
private theorem box12112_31_gram203_checked : box12112_31_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram202_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram203_run box12112_31_gram203_left_eq box12112_31_gram203_right_eq box12112_31_gram204_checked box12112_31_gram215_checked

private def box12112_31_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram202_right.bind (run row12112Orientation.signs 4 0x7285753272838652))).map Grid.toRows)
private def box12112_31_gram216_run0 : Option (Grid 12) := box12112_31_gram216_run0Rows.map Grid.ofRows
private theorem box12112_31_gram216_run0_eq : (box12112_31_gram202_right.bind (run row12112Orientation.signs 4 0x7285753272838652)) = box12112_31_gram216_run0 := by decide +kernel

private theorem box12112_31_gram216_run : box12112_31_gram202_right.bind (run row12112Orientation.signs 4 0x7285753272838652) = box12112_31_gram216_run0 :=
  box12112_31_gram216_run0_eq

private def box12112_31_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram216_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram216_left : Option (Grid 12) := box12112_31_gram216_leftRows.map Grid.ofRows
private theorem box12112_31_gram216_left_eq : splitChild? row12112Orientation.signs box12112_31_gram216_run0 0 0 2 3 (36331608302049) false = box12112_31_gram216_left := by decide +kernel

private def box12112_31_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram216_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram216_right : Option (Grid 12) := box12112_31_gram216_rightRows.map Grid.ofRows
private theorem box12112_31_gram216_right_eq : splitChild? row12112Orientation.signs box12112_31_gram216_run0 0 0 2 3 (36331608302049) true = box12112_31_gram216_right := by decide +kernel

private def box12112_31_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram216_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b3727132b276b165728353822130))).map Grid.toRows)
private def box12112_31_gram217_run0 : Option (Grid 12) := box12112_31_gram217_run0Rows.map Grid.ofRows
private theorem box12112_31_gram217_run0_eq : (box12112_31_gram216_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b3727132b276b165728353822130)) = box12112_31_gram217_run0 := by decide +kernel

private theorem box12112_31_gram217_run : box12112_31_gram216_left.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b3727132b276b165728353822130) = box12112_31_gram217_run0 :=
  box12112_31_gram217_run0_eq

private def box12112_31_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram217_run0 0 0 3 6 (-18770738986534) false).map Grid.toRows)
private def box12112_31_gram217_left : Option (Grid 12) := box12112_31_gram217_leftRows.map Grid.ofRows
private theorem box12112_31_gram217_left_eq : splitChild? row12112Orientation.signs box12112_31_gram217_run0 0 0 3 6 (-18770738986534) false = box12112_31_gram217_left := by decide +kernel

private def box12112_31_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram217_run0 0 0 3 6 (-18770738986534) true).map Grid.toRows)
private def box12112_31_gram217_right : Option (Grid 12) := box12112_31_gram217_rightRows.map Grid.ofRows
private theorem box12112_31_gram217_right_eq : splitChild? row12112Orientation.signs box12112_31_gram217_run0 0 0 3 6 (-18770738986534) true = box12112_31_gram217_right := by decide +kernel

private def box12112_31_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram217_left.bind (run row12112Orientation.signs 15 0xa285b132a8b5a194b3729172b832b5329286b2638163b372863265326132))).map Grid.toRows)
private def box12112_31_gram218_run0 : Option (Grid 12) := box12112_31_gram218_run0Rows.map Grid.ofRows
private theorem box12112_31_gram218_run0_eq : (box12112_31_gram217_left.bind (run row12112Orientation.signs 15 0xa285b132a8b5a194b3729172b832b5329286b2638163b372863265326132)) = box12112_31_gram218_run0 := by decide +kernel

private theorem box12112_31_gram218_run : box12112_31_gram217_left.bind (run row12112Orientation.signs 15 0xa285b132a8b5a194b3729172b832b5329286b2638163b372863265326132) = box12112_31_gram218_run0 :=
  box12112_31_gram218_run0_eq

private def box12112_31_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram218_run0 0 0 2 8 (-148073848626442) false).map Grid.toRows)
private def box12112_31_gram218_left : Option (Grid 12) := box12112_31_gram218_leftRows.map Grid.ofRows
private theorem box12112_31_gram218_left_eq : splitChild? row12112Orientation.signs box12112_31_gram218_run0 0 0 2 8 (-148073848626442) false = box12112_31_gram218_left := by decide +kernel

private def box12112_31_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram218_run0 0 0 2 8 (-148073848626442) true).map Grid.toRows)
private def box12112_31_gram218_right : Option (Grid 12) := box12112_31_gram218_rightRows.map Grid.ofRows
private theorem box12112_31_gram218_right_eq : splitChild? row12112Orientation.signs box12112_31_gram218_run0 0 0 2 8 (-148073848626442) true = box12112_31_gram218_right := by decide +kernel

private def box12112_31_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram218_left.bind (run row12112Orientation.signs 12 0x51baa1b8a8b5b1a5a194b563516391726532928653828632))).map Grid.toRows)
private def box12112_31_gram219_run0 : Option (Grid 12) := box12112_31_gram219_run0Rows.map Grid.ofRows
private theorem box12112_31_gram219_run0_eq : (box12112_31_gram218_left.bind (run row12112Orientation.signs 12 0x51baa1b8a8b5b1a5a194b563516391726532928653828632)) = box12112_31_gram219_run0 := by decide +kernel

private theorem box12112_31_gram219_run : box12112_31_gram218_left.bind (run row12112Orientation.signs 12 0x51baa1b8a8b5b1a5a194b563516391726532928653828632) = box12112_31_gram219_run0 :=
  box12112_31_gram219_run0_eq

def box12112_31_gram219 : Tree 12 := .close 12 0x51baa1b8a8b5b1a5a194b563516391726532928653828632
private theorem box12112_31_gram219_checked : box12112_31_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram218_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram219_run (by decide +kernel)

private def box12112_31_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram218_right.bind (run row12112Orientation.signs 12 0x51baa1b8a8b5b1a5b563516365825382a182b83286328132))).map Grid.toRows)
private def box12112_31_gram220_run0 : Option (Grid 12) := box12112_31_gram220_run0Rows.map Grid.ofRows
private theorem box12112_31_gram220_run0_eq : (box12112_31_gram218_right.bind (run row12112Orientation.signs 12 0x51baa1b8a8b5b1a5b563516365825382a182b83286328132)) = box12112_31_gram220_run0 := by decide +kernel

private theorem box12112_31_gram220_run : box12112_31_gram218_right.bind (run row12112Orientation.signs 12 0x51baa1b8a8b5b1a5b563516365825382a182b83286328132) = box12112_31_gram220_run0 :=
  box12112_31_gram220_run0_eq

def box12112_31_gram220 : Tree 12 := .close 12 0x51baa1b8a8b5b1a5b563516365825382a182b83286328132
private theorem box12112_31_gram220_checked : box12112_31_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram218_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram220_run (by decide +kernel)

def box12112_31_gram218 : Tree 12 := .split 15 0xa285b132a8b5a194b3729172b832b5329286b2638163b372863265326132 2 8 (-148073848626442) box12112_31_gram219 box12112_31_gram220
private theorem box12112_31_gram218_checked : box12112_31_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram217_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram218_run box12112_31_gram218_left_eq box12112_31_gram218_right_eq box12112_31_gram219_checked box12112_31_gram220_checked

private def box12112_31_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram217_right.bind (run row12112Orientation.signs 20 0xb132a8b5a285b563b372b832a8b5a194b863b563b263b37291729286b2638163b372863265326132))).map Grid.toRows)
private def box12112_31_gram221_run0 : Option (Grid 12) := box12112_31_gram221_run0Rows.map Grid.ofRows
private theorem box12112_31_gram221_run0_eq : (box12112_31_gram217_right.bind (run row12112Orientation.signs 20 0xb132a8b5a285b563b372b832a8b5a194b863b563b263b37291729286b2638163b372863265326132)) = box12112_31_gram221_run0 := by decide +kernel

private theorem box12112_31_gram221_run : box12112_31_gram217_right.bind (run row12112Orientation.signs 20 0xb132a8b5a285b563b372b832a8b5a194b863b563b263b37291729286b2638163b372863265326132) = box12112_31_gram221_run0 :=
  box12112_31_gram221_run0_eq

private def box12112_31_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram221_run0 0 0 2 8 (-148073848626442) false).map Grid.toRows)
private def box12112_31_gram221_left : Option (Grid 12) := box12112_31_gram221_leftRows.map Grid.ofRows
private theorem box12112_31_gram221_left_eq : splitChild? row12112Orientation.signs box12112_31_gram221_run0 0 0 2 8 (-148073848626442) false = box12112_31_gram221_left := by decide +kernel

private def box12112_31_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram221_run0 0 0 2 8 (-148073848626442) true).map Grid.toRows)
private def box12112_31_gram221_right : Option (Grid 12) := box12112_31_gram221_rightRows.map Grid.ofRows
private theorem box12112_31_gram221_right_eq : splitChild? row12112Orientation.signs box12112_31_gram221_run0 0 0 2 8 (-148073848626442) true = box12112_31_gram221_right := by decide +kernel

private def box12112_31_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram221_left.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b1a5a194b5635163b37291729286728386328132))).map Grid.toRows)
private def box12112_31_gram222_run0 : Option (Grid 12) := box12112_31_gram222_run0Rows.map Grid.ofRows
private theorem box12112_31_gram222_run0_eq : (box12112_31_gram221_left.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b1a5a194b5635163b37291729286728386328132)) = box12112_31_gram222_run0 := by decide +kernel

private theorem box12112_31_gram222_run : box12112_31_gram221_left.bind (run row12112Orientation.signs 13 0x51baa1b8a8b5b1a5a194b5635163b37291729286728386328132) = box12112_31_gram222_run0 :=
  box12112_31_gram222_run0_eq

def box12112_31_gram222 : Tree 12 := .close 13 0x51baa1b8a8b5b1a5a194b5635163b37291729286728386328132
private theorem box12112_31_gram222_checked : box12112_31_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram221_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram222_run (by decide +kernel)

private def box12112_31_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram221_right.bind (run row12112Orientation.signs 12 0x51baa1b8a8b5b1a5b563516365825382a182b83286328132))).map Grid.toRows)
private def box12112_31_gram223_run0 : Option (Grid 12) := box12112_31_gram223_run0Rows.map Grid.ofRows
private theorem box12112_31_gram223_run0_eq : (box12112_31_gram221_right.bind (run row12112Orientation.signs 12 0x51baa1b8a8b5b1a5b563516365825382a182b83286328132)) = box12112_31_gram223_run0 := by decide +kernel

private theorem box12112_31_gram223_run : box12112_31_gram221_right.bind (run row12112Orientation.signs 12 0x51baa1b8a8b5b1a5b563516365825382a182b83286328132) = box12112_31_gram223_run0 :=
  box12112_31_gram223_run0_eq

def box12112_31_gram223 : Tree 12 := .close 12 0x51baa1b8a8b5b1a5b563516365825382a182b83286328132
private theorem box12112_31_gram223_checked : box12112_31_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram221_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram223_run (by decide +kernel)

def box12112_31_gram221 : Tree 12 := .split 20 0xb132a8b5a285b563b372b832a8b5a194b863b563b263b37291729286b2638163b372863265326132 2 8 (-148073848626442) box12112_31_gram222 box12112_31_gram223
private theorem box12112_31_gram221_checked : box12112_31_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram217_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram221_run box12112_31_gram221_left_eq box12112_31_gram221_right_eq box12112_31_gram222_checked box12112_31_gram223_checked

def box12112_31_gram217 : Tree 12 := .split 12 0xb263b372b263b372b263b3727132b276b165728353822130 3 6 (-18770738986534) box12112_31_gram218 box12112_31_gram221
private theorem box12112_31_gram217_checked : box12112_31_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram216_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram217_run box12112_31_gram217_left_eq box12112_31_gram217_right_eq box12112_31_gram218_checked box12112_31_gram221_checked

private def box12112_31_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram216_right.bind (run row12112Orientation.signs 12 0x9271713242109286b1657283917286528632653281322130))).map Grid.toRows)
private def box12112_31_gram224_run0 : Option (Grid 12) := box12112_31_gram224_run0Rows.map Grid.ofRows
private theorem box12112_31_gram224_run0_eq : (box12112_31_gram216_right.bind (run row12112Orientation.signs 12 0x9271713242109286b1657283917286528632653281322130)) = box12112_31_gram224_run0 := by decide +kernel

private theorem box12112_31_gram224_run : box12112_31_gram216_right.bind (run row12112Orientation.signs 12 0x9271713242109286b1657283917286528632653281322130) = box12112_31_gram224_run0 :=
  box12112_31_gram224_run0_eq

private def box12112_31_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram224_run0 0 0 3 6 (-18770738986534) false).map Grid.toRows)
private def box12112_31_gram224_left : Option (Grid 12) := box12112_31_gram224_leftRows.map Grid.ofRows
private theorem box12112_31_gram224_left_eq : splitChild? row12112Orientation.signs box12112_31_gram224_run0 0 0 3 6 (-18770738986534) false = box12112_31_gram224_left := by decide +kernel

private def box12112_31_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram224_run0 0 0 3 6 (-18770738986534) true).map Grid.toRows)
private def box12112_31_gram224_right : Option (Grid 12) := box12112_31_gram224_rightRows.map Grid.ofRows
private theorem box12112_31_gram224_right_eq : splitChild? row12112Orientation.signs box12112_31_gram224_run0 0 0 3 6 (-18770738986534) true = box12112_31_gram224_right := by decide +kernel

private def box12112_31_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram224_left.bind (run row12112Orientation.signs 12 0x84919183936281969286a194918381639362863261326032))).map Grid.toRows)
private def box12112_31_gram225_run0 : Option (Grid 12) := box12112_31_gram225_run0Rows.map Grid.ofRows
private theorem box12112_31_gram225_run0_eq : (box12112_31_gram224_left.bind (run row12112Orientation.signs 12 0x84919183936281969286a194918381639362863261326032)) = box12112_31_gram225_run0 := by decide +kernel

private theorem box12112_31_gram225_run : box12112_31_gram224_left.bind (run row12112Orientation.signs 12 0x84919183936281969286a194918381639362863261326032) = box12112_31_gram225_run0 :=
  box12112_31_gram225_run0_eq

private def box12112_31_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram225_run0 0 0 2 8 (-148073848626442) false).map Grid.toRows)
private def box12112_31_gram225_left : Option (Grid 12) := box12112_31_gram225_leftRows.map Grid.ofRows
private theorem box12112_31_gram225_left_eq : splitChild? row12112Orientation.signs box12112_31_gram225_run0 0 0 2 8 (-148073848626442) false = box12112_31_gram225_left := by decide +kernel

private def box12112_31_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram225_run0 0 0 2 8 (-148073848626442) true).map Grid.toRows)
private def box12112_31_gram225_right : Option (Grid 12) := box12112_31_gram225_rightRows.map Grid.ofRows
private theorem box12112_31_gram225_right_eq : splitChild? row12112Orientation.signs box12112_31_gram225_run0 0 0 2 8 (-148073848626442) true = box12112_31_gram225_right := by decide +kernel

private def box12112_31_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram225_left.bind (run row12112Orientation.signs 16 0x6321619464818461849064808692906284914081927181969286728386328132))).map Grid.toRows)
private def box12112_31_gram226_run0 : Option (Grid 12) := box12112_31_gram226_run0Rows.map Grid.ofRows
private theorem box12112_31_gram226_run0_eq : (box12112_31_gram225_left.bind (run row12112Orientation.signs 16 0x6321619464818461849064808692906284914081927181969286728386328132)) = box12112_31_gram226_run0 := by decide +kernel

private theorem box12112_31_gram226_run : box12112_31_gram225_left.bind (run row12112Orientation.signs 16 0x6321619464818461849064808692906284914081927181969286728386328132) = box12112_31_gram226_run0 :=
  box12112_31_gram226_run0_eq

def box12112_31_gram226 : Tree 12 := .close 16 0x6321619464818461849064808692906284914081927181969286728386328132
private theorem box12112_31_gram226_checked : box12112_31_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram225_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram226_run (by decide +kernel)

private def box12112_31_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram225_right.bind (run row12112Orientation.signs 32 0x4362643242b1b4814281b871b271b861846143618490648061b742979086b1a5b563b263b163b3726532b1327132513284914391408192719071702191869086b376b276768372835382806286328132))).map Grid.toRows)
private def box12112_31_gram227_run0 : Option (Grid 12) := box12112_31_gram227_run0Rows.map Grid.ofRows
private theorem box12112_31_gram227_run0_eq : (box12112_31_gram225_right.bind (run row12112Orientation.signs 32 0x4362643242b1b4814281b871b271b861846143618490648061b742979086b1a5b563b263b163b3726532b1327132513284914391408192719071702191869086b376b276768372835382806286328132)) = box12112_31_gram227_run0 := by decide +kernel

private def box12112_31_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram227_run0.bind (run row12112Orientation.signs 8 0x4362643242b1b4814281b871b271b861))).map Grid.toRows)
private def box12112_31_gram227_run32 : Option (Grid 12) := box12112_31_gram227_run32Rows.map Grid.ofRows
private theorem box12112_31_gram227_run32_eq : (box12112_31_gram227_run0.bind (run row12112Orientation.signs 8 0x4362643242b1b4814281b871b271b861)) = box12112_31_gram227_run32 := by decide +kernel

private theorem box12112_31_gram227_run : box12112_31_gram225_right.bind (run row12112Orientation.signs 40 0x4362643242b1b4814281b871b271b861846143618490648061b742979086b1a5b563b263b163b3726532b1327132513284914391408192719071702191869086b376b276768372835382806286328132) = box12112_31_gram227_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x4362643242b1b4814281b871b271b861846143618490648061b742979086b1a5b563b263b163b3726532b1327132513284914391408192719071702191869086b376b276768372835382806286328132 box12112_31_gram227_run0_eq (box12112_31_gram227_run32_eq)

def box12112_31_gram227 : Tree 12 := .close 40 0x4362643242b1b4814281b871b271b861846143618490648061b742979086b1a5b563b263b163b3726532b1327132513284914391408192719071702191869086b376b276768372835382806286328132
private theorem box12112_31_gram227_checked : box12112_31_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram225_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram227_run (by decide +kernel)

def box12112_31_gram225 : Tree 12 := .split 12 0x84919183936281969286a194918381639362863261326032 2 8 (-148073848626442) box12112_31_gram226 box12112_31_gram227
private theorem box12112_31_gram225_checked : box12112_31_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram224_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram225_run box12112_31_gram225_left_eq box12112_31_gram225_right_eq box12112_31_gram226_checked box12112_31_gram227_checked

private def box12112_31_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram224_right.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372a1949183b26393629286b376768381638652763265326132))).map Grid.toRows)
private def box12112_31_gram228_run0 : Option (Grid 12) := box12112_31_gram228_run0Rows.map Grid.ofRows
private theorem box12112_31_gram228_run0_eq : (box12112_31_gram224_right.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372a1949183b26393629286b376768381638652763265326132)) = box12112_31_gram228_run0 := by decide +kernel

private theorem box12112_31_gram228_run : box12112_31_gram224_right.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372a1949183b26393629286b376768381638652763265326132) = box12112_31_gram228_run0 :=
  box12112_31_gram228_run0_eq

private def box12112_31_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram228_run0 0 0 2 8 (-148073848626442) false).map Grid.toRows)
private def box12112_31_gram228_left : Option (Grid 12) := box12112_31_gram228_leftRows.map Grid.ofRows
private theorem box12112_31_gram228_left_eq : splitChild? row12112Orientation.signs box12112_31_gram228_run0 0 0 2 8 (-148073848626442) false = box12112_31_gram228_left := by decide +kernel

private def box12112_31_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram228_run0 0 0 2 8 (-148073848626442) true).map Grid.toRows)
private def box12112_31_gram228_right : Option (Grid 12) := box12112_31_gram228_rightRows.map Grid.ofRows
private theorem box12112_31_gram228_right_eq : splitChild? row12112Orientation.signs box12112_31_gram228_run0 0 0 2 8 (-148073848626442) true = box12112_31_gram228_right := by decide +kernel

private def box12112_31_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram228_left.bind (run row12112Orientation.signs 32 0x42b3b263426343b2b372b4324281436164518490421054bab563b263b372b4324391408190714297978374839183b263b3729362713251327032849143917481927151208196928672839183b2635082b372863281328032))).map Grid.toRows)
private def box12112_31_gram229_run0 : Option (Grid 12) := box12112_31_gram229_run0Rows.map Grid.ofRows
private theorem box12112_31_gram229_run0_eq : (box12112_31_gram228_left.bind (run row12112Orientation.signs 32 0x42b3b263426343b2b372b4324281436164518490421054bab563b263b372b4324391408190714297978374839183b263b3729362713251327032849143917481927151208196928672839183b2635082b372863281328032)) = box12112_31_gram229_run0 := by decide +kernel

private def box12112_31_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram229_run0.bind (run row12112Orientation.signs 12 0x42b3b263426343b2b372b4324281436164518490421054ba))).map Grid.toRows)
private def box12112_31_gram229_run32 : Option (Grid 12) := box12112_31_gram229_run32Rows.map Grid.ofRows
private theorem box12112_31_gram229_run32_eq : (box12112_31_gram229_run0.bind (run row12112Orientation.signs 12 0x42b3b263426343b2b372b4324281436164518490421054ba)) = box12112_31_gram229_run32 := by decide +kernel

private theorem box12112_31_gram229_run : box12112_31_gram228_left.bind (run row12112Orientation.signs 44 0x42b3b263426343b2b372b4324281436164518490421054bab563b263b372b4324391408190714297978374839183b263b3729362713251327032849143917481927151208196928672839183b2635082b372863281328032) = box12112_31_gram229_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x42b3b263426343b2b372b4324281436164518490421054bab563b263b372b4324391408190714297978374839183b263b3729362713251327032849143917481927151208196928672839183b2635082b372863281328032 box12112_31_gram229_run0_eq (box12112_31_gram229_run32_eq)

def box12112_31_gram229 : Tree 12 := .close 44 0x42b3b263426343b2b372b4324281436164518490421054bab563b263b372b4324391408190714297978374839183b263b3729362713251327032849143917481927151208196928672839183b2635082b372863281328032
private theorem box12112_31_gram229_checked : box12112_31_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram228_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram229_run (by decide +kernel)

private def box12112_31_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram228_right.bind (run row12112Orientation.signs 11 0xb1a5b563b372b1726532713251327283b2635382b372))).map Grid.toRows)
private def box12112_31_gram230_run0 : Option (Grid 12) := box12112_31_gram230_run0Rows.map Grid.ofRows
private theorem box12112_31_gram230_run0_eq : (box12112_31_gram228_right.bind (run row12112Orientation.signs 11 0xb1a5b563b372b1726532713251327283b2635382b372)) = box12112_31_gram230_run0 := by decide +kernel

private theorem box12112_31_gram230_run : box12112_31_gram228_right.bind (run row12112Orientation.signs 11 0xb1a5b563b372b1726532713251327283b2635382b372) = box12112_31_gram230_run0 :=
  box12112_31_gram230_run0_eq

def box12112_31_gram230 : Tree 12 := .close 11 0xb1a5b563b372b1726532713251327283b2635382b372
private theorem box12112_31_gram230_checked : box12112_31_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram228_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram230_run (by decide +kernel)

def box12112_31_gram228 : Tree 12 := .split 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372a1949183b26393629286b376768381638652763265326132 2 8 (-148073848626442) box12112_31_gram229 box12112_31_gram230
private theorem box12112_31_gram228_checked : box12112_31_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram224_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram228_run box12112_31_gram228_left_eq box12112_31_gram228_right_eq box12112_31_gram229_checked box12112_31_gram230_checked

def box12112_31_gram224 : Tree 12 := .split 12 0x9271713242109286b1657283917286528632653281322130 3 6 (-18770738986534) box12112_31_gram225 box12112_31_gram228
private theorem box12112_31_gram224_checked : box12112_31_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram216_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram224_run box12112_31_gram224_left_eq box12112_31_gram224_right_eq box12112_31_gram225_checked box12112_31_gram228_checked

def box12112_31_gram216 : Tree 12 := .split 4 0x7285753272838652 2 3 (36331608302049) box12112_31_gram217 box12112_31_gram224
private theorem box12112_31_gram216_checked : box12112_31_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram202_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram216_run box12112_31_gram216_left_eq box12112_31_gram216_right_eq box12112_31_gram217_checked box12112_31_gram224_checked

def box12112_31_gram202 : Tree 12 := .split 1 0x8673 2 8 (-153676122173987) box12112_31_gram203 box12112_31_gram216
theorem box12112_31_gram202_checked : box12112_31_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram201_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram202_run box12112_31_gram202_left_eq box12112_31_gram202_right_eq box12112_31_gram203_checked box12112_31_gram216_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
