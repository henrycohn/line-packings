module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17463 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17463_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17463Pattern row17463Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box17463_3_start : Option (Grid 12) := box17463_3_startRows.map Grid.ofRows
private theorem box17463_3_start_eq : (some (angleStart row17463Pattern row17463Cuts (206743370393976, 207112806300908))) = box17463_3_start := by decide +kernel

private def box17463_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_3_start.bind (run row17463Orientation.signs 32 0x64ba71b88795b6a487b19871712064ba87b1914387b2a1824321213071203210b276b6a47094b6742130321064bab6a4b67440312130321064ba42ba21a871b4b6a24391b281))).map Grid.toRows)
private def box17463_3_gram0_run0 : Option (Grid 12) := box17463_3_gram0_run0Rows.map Grid.ofRows
private theorem box17463_3_gram0_run0_eq : (box17463_3_start.bind (run row17463Orientation.signs 32 0x64ba71b88795b6a487b19871712064ba87b1914387b2a1824321213071203210b276b6a47094b6742130321064bab6a4b67440312130321064ba42ba21a871b4b6a24391b281)) = box17463_3_gram0_run0 := by decide +kernel

private def box17463_3_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_3_gram0_run0.bind (run row17463Orientation.signs 3 0x64ba71b88795))).map Grid.toRows)
private def box17463_3_gram0_run32 : Option (Grid 12) := box17463_3_gram0_run32Rows.map Grid.ofRows
private theorem box17463_3_gram0_run32_eq : (box17463_3_gram0_run0.bind (run row17463Orientation.signs 3 0x64ba71b88795)) = box17463_3_gram0_run32 := by decide +kernel

private theorem box17463_3_gram0_run : box17463_3_start.bind (run row17463Orientation.signs 35 0x64ba71b88795b6a487b19871712064ba87b1914387b2a1824321213071203210b276b6a47094b6742130321064bab6a4b67440312130321064ba42ba21a871b4b6a24391b281) = box17463_3_gram0_run32 :=
  run_from_eq row17463Orientation.signs 32 3 0x64ba71b88795b6a487b19871712064ba87b1914387b2a1824321213071203210b276b6a47094b6742130321064bab6a4b67440312130321064ba42ba21a871b4b6a24391b281 box17463_3_gram0_run0_eq (box17463_3_gram0_run32_eq)

private def box17463_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_3_gram0_run32 0 0 7 10 (-142287572221285) false).map Grid.toRows)
private def box17463_3_gram0_left : Option (Grid 12) := box17463_3_gram0_leftRows.map Grid.ofRows
private theorem box17463_3_gram0_left_eq : splitChild? row17463Orientation.signs box17463_3_gram0_run32 0 0 7 10 (-142287572221285) false = box17463_3_gram0_left := by decide +kernel

private def box17463_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_3_gram0_run32 0 0 7 10 (-142287572221285) true).map Grid.toRows)
private def box17463_3_gram0_right : Option (Grid 12) := box17463_3_gram0_rightRows.map Grid.ofRows
private theorem box17463_3_gram0_right_eq : splitChild? row17463Orientation.signs box17463_3_gram0_run32 0 0 7 10 (-142287572221285) true = box17463_3_gram0_right := by decide +kernel

private def box17463_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_3_gram0_left.bind (run row17463Orientation.signs 22 0xa041403143104031431040314310409797a6a096a9859871a0414031431071b8409797a68795a985a9649871))).map Grid.toRows)
private def box17463_3_gram1_run0 : Option (Grid 12) := box17463_3_gram1_run0Rows.map Grid.ofRows
private theorem box17463_3_gram1_run0_eq : (box17463_3_gram0_left.bind (run row17463Orientation.signs 22 0xa041403143104031431040314310409797a6a096a9859871a0414031431071b8409797a68795a985a9649871)) = box17463_3_gram1_run0 := by decide +kernel

private theorem box17463_3_gram1_run : box17463_3_gram0_left.bind (run row17463Orientation.signs 22 0xa041403143104031431040314310409797a6a096a9859871a0414031431071b8409797a68795a985a9649871) = box17463_3_gram1_run0 :=
  box17463_3_gram1_run0_eq

private def box17463_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_3_gram1_run0 0 0 7 10 (-174700189261097) false).map Grid.toRows)
private def box17463_3_gram1_left : Option (Grid 12) := box17463_3_gram1_leftRows.map Grid.ofRows
private theorem box17463_3_gram1_left_eq : splitChild? row17463Orientation.signs box17463_3_gram1_run0 0 0 7 10 (-174700189261097) false = box17463_3_gram1_left := by decide +kernel

private def box17463_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_3_gram1_run0 0 0 7 10 (-174700189261097) true).map Grid.toRows)
private def box17463_3_gram1_right : Option (Grid 12) := box17463_3_gram1_rightRows.map Grid.ofRows
private theorem box17463_3_gram1_right_eq : splitChild? row17463Orientation.signs box17463_3_gram1_run0 0 0 7 10 (-174700189261097) true = box17463_3_gram1_right := by decide +kernel

private def box17463_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_3_gram1_left.bind (run row17463Orientation.signs 32 0xa2b882b7a897b29792b6b9a697a68795a985b983a8b2a892b382b672756287b1b281b32192a0b69065907190a9602130321021a8b297b09797a6a0968295b0a48193b9839083914398a280a250a26592b382918260728032b971a0414031b32192a07190a96021304310321021a8b297b097409797a6a096829570949083914398a280a28032b981b971a041403192a07190a96021304310321021a8409797a6a0968295b1a4b9839083914398a280a2b382a18291828032a0414031b32192a0a96021304310321021a8409797a6829598a2a041403192a0a96021304310321021a882b7409797a6879565a2a0414031a9604310b2a7409797a692a6a276a0414031a9604310))).map Grid.toRows)
private def box17463_3_gram2_run0 : Option (Grid 12) := box17463_3_gram2_run0Rows.map Grid.ofRows
private theorem box17463_3_gram2_run0_eq : (box17463_3_gram1_left.bind (run row17463Orientation.signs 32 0xa2b882b7a897b29792b6b9a697a68795a985b983a8b2a892b382b672756287b1b281b32192a0b69065907190a9602130321021a8b297b09797a6a0968295b0a48193b9839083914398a280a250a26592b382918260728032b971a0414031b32192a07190a96021304310321021a8b297b097409797a6a096829570949083914398a280a28032b981b971a041403192a07190a96021304310321021a8409797a6a0968295b1a4b9839083914398a280a2b382a18291828032a0414031b32192a0a96021304310321021a8409797a6829598a2a041403192a0a96021304310321021a882b7409797a6879565a2a0414031a9604310b2a7409797a692a6a276a0414031a9604310)) = box17463_3_gram2_run0 := by decide +kernel

private def box17463_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_3_gram2_run0.bind (run row17463Orientation.signs 32 0xa2b882b7a897b29792b6b9a697a68795a985b983a8b2a892b382b672756287b1b281b32192a0b69065907190a9602130321021a8b297b09797a6a0968295b0a48193b9839083914398a280a250a26592b382918260728032b971a0414031b32192a07190a96021304310321021a8b297b097409797a6a096829570949083914398a280a28032b981b971a041403192a07190a96021304310321021a8409797a6a0968295b1a4b9839083914398a280a2b382a18291828032a0414031b32192a0a96021304310))).map Grid.toRows)
private def box17463_3_gram2_run32 : Option (Grid 12) := box17463_3_gram2_run32Rows.map Grid.ofRows
private theorem box17463_3_gram2_run32_eq : (box17463_3_gram2_run0.bind (run row17463Orientation.signs 32 0xa2b882b7a897b29792b6b9a697a68795a985b983a8b2a892b382b672756287b1b281b32192a0b69065907190a9602130321021a8b297b09797a6a0968295b0a48193b9839083914398a280a250a26592b382918260728032b971a0414031b32192a07190a96021304310321021a8b297b097409797a6a096829570949083914398a280a28032b981b971a041403192a07190a96021304310321021a8409797a6a0968295b1a4b9839083914398a280a2b382a18291828032a0414031b32192a0a96021304310)) = box17463_3_gram2_run32 := by decide +kernel

private def box17463_3_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_3_gram2_run32.bind (run row17463Orientation.signs 32 0xa2b882b7a897b29792b6b9a697a68795a985b983a8b2a892b382b672756287b1b281b32192a0b69065907190a9602130321021a8b297b09797a6a0968295b0a48193b9839083914398a280a250a26592b382918260728032b971a0414031b32192a07190a96021304310321021a8b297b097409797a6a096829570949083914398a280a28032))).map Grid.toRows)
private def box17463_3_gram2_run64 : Option (Grid 12) := box17463_3_gram2_run64Rows.map Grid.ofRows
private theorem box17463_3_gram2_run64_eq : (box17463_3_gram2_run32.bind (run row17463Orientation.signs 32 0xa2b882b7a897b29792b6b9a697a68795a985b983a8b2a892b382b672756287b1b281b32192a0b69065907190a9602130321021a8b297b09797a6a0968295b0a48193b9839083914398a280a250a26592b382918260728032b971a0414031b32192a07190a96021304310321021a8b297b097409797a6a096829570949083914398a280a28032)) = box17463_3_gram2_run64 := by decide +kernel

private def box17463_3_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_3_gram2_run64.bind (run row17463Orientation.signs 32 0xa2b882b7a897b29792b6b9a697a68795a985b983a8b2a892b382b672756287b1b281b32192a0b69065907190a9602130321021a8b297b09797a6a0968295b0a48193b9839083))).map Grid.toRows)
private def box17463_3_gram2_run96 : Option (Grid 12) := box17463_3_gram2_run96Rows.map Grid.ofRows
private theorem box17463_3_gram2_run96_eq : (box17463_3_gram2_run64.bind (run row17463Orientation.signs 32 0xa2b882b7a897b29792b6b9a697a68795a985b983a8b2a892b382b672756287b1b281b32192a0b69065907190a9602130321021a8b297b09797a6a0968295b0a48193b9839083)) = box17463_3_gram2_run96 := by decide +kernel

private def box17463_3_gram2_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_3_gram2_run96.bind (run row17463Orientation.signs 3 0xa2b882b7a897))).map Grid.toRows)
private def box17463_3_gram2_run128 : Option (Grid 12) := box17463_3_gram2_run128Rows.map Grid.ofRows
private theorem box17463_3_gram2_run128_eq : (box17463_3_gram2_run96.bind (run row17463Orientation.signs 3 0xa2b882b7a897)) = box17463_3_gram2_run128 := by decide +kernel

private theorem box17463_3_gram2_run : box17463_3_gram1_left.bind (run row17463Orientation.signs 131 0xa2b882b7a897b29792b6b9a697a68795a985b983a8b2a892b382b672756287b1b281b32192a0b69065907190a9602130321021a8b297b09797a6a0968295b0a48193b9839083914398a280a250a26592b382918260728032b971a0414031b32192a07190a96021304310321021a8b297b097409797a6a096829570949083914398a280a28032b981b971a041403192a07190a96021304310321021a8409797a6a0968295b1a4b9839083914398a280a2b382a18291828032a0414031b32192a0a96021304310321021a8409797a6829598a2a041403192a0a96021304310321021a882b7409797a6879565a2a0414031a9604310b2a7409797a692a6a276a0414031a9604310) = box17463_3_gram2_run128 :=
  run_from_eq row17463Orientation.signs 32 99 0xa2b882b7a897b29792b6b9a697a68795a985b983a8b2a892b382b672756287b1b281b32192a0b69065907190a9602130321021a8b297b09797a6a0968295b0a48193b9839083914398a280a250a26592b382918260728032b971a0414031b32192a07190a96021304310321021a8b297b097409797a6a096829570949083914398a280a28032b981b971a041403192a07190a96021304310321021a8409797a6a0968295b1a4b9839083914398a280a2b382a18291828032a0414031b32192a0a96021304310321021a8409797a6829598a2a041403192a0a96021304310321021a882b7409797a6879565a2a0414031a9604310b2a7409797a692a6a276a0414031a9604310 box17463_3_gram2_run0_eq (run_from_eq row17463Orientation.signs 32 67 0xa2b882b7a897b29792b6b9a697a68795a985b983a8b2a892b382b672756287b1b281b32192a0b69065907190a9602130321021a8b297b09797a6a0968295b0a48193b9839083914398a280a250a26592b382918260728032b971a0414031b32192a07190a96021304310321021a8b297b097409797a6a096829570949083914398a280a28032b981b971a041403192a07190a96021304310321021a8409797a6a0968295b1a4b9839083914398a280a2b382a18291828032a0414031b32192a0a96021304310 box17463_3_gram2_run32_eq (run_from_eq row17463Orientation.signs 32 35 0xa2b882b7a897b29792b6b9a697a68795a985b983a8b2a892b382b672756287b1b281b32192a0b69065907190a9602130321021a8b297b09797a6a0968295b0a48193b9839083914398a280a250a26592b382918260728032b971a0414031b32192a07190a96021304310321021a8b297b097409797a6a096829570949083914398a280a28032 box17463_3_gram2_run64_eq (run_from_eq row17463Orientation.signs 32 3 0xa2b882b7a897b29792b6b9a697a68795a985b983a8b2a892b382b672756287b1b281b32192a0b69065907190a9602130321021a8b297b09797a6a0968295b0a48193b9839083 box17463_3_gram2_run96_eq (box17463_3_gram2_run128_eq))))

def box17463_3_gram2 : Tree 12 := .close 131 0xa2b882b7a897b29792b6b9a697a68795a985b983a8b2a892b382b672756287b1b281b32192a0b69065907190a9602130321021a8b297b09797a6a0968295b0a48193b9839083914398a280a250a26592b382918260728032b971a0414031b32192a07190a96021304310321021a8b297b097409797a6a096829570949083914398a280a28032b981b971a041403192a07190a96021304310321021a8409797a6a0968295b1a4b9839083914398a280a2b382a18291828032a0414031b32192a0a96021304310321021a8409797a6829598a2a041403192a0a96021304310321021a882b7409797a6879565a2a0414031a9604310b2a7409797a692a6a276a0414031a9604310
private theorem box17463_3_gram2_checked : box17463_3_gram2.checkToFrom row17463Orientation.signs (fun _ => false) box17463_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box17463_3_gram2_run (by decide +kernel)

private def box17463_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_3_gram1_right.bind (run row17463Orientation.signs 32 0xb9769785b6a4b694b983b3a2b382756287b1b9719871a3216590654021307120321064ba71b821a850974097b27682a58795b6a4b1a49174b9839143a3b2b6a270a260a250a2b382a182a0414031b321432121307120321074ba64ba42ba21a8b6a7b2a7409797a6a276))).map Grid.toRows)
private def box17463_3_gram3_run0 : Option (Grid 12) := box17463_3_gram3_run0Rows.map Grid.ofRows
private theorem box17463_3_gram3_run0_eq : (box17463_3_gram1_right.bind (run row17463Orientation.signs 32 0xb9769785b6a4b694b983b3a2b382756287b1b9719871a3216590654021307120321064ba71b821a850974097b27682a58795b6a4b1a49174b9839143a3b2b6a270a260a250a2b382a182a0414031b321432121307120321074ba64ba42ba21a8b6a7b2a7409797a6a276)) = box17463_3_gram3_run0 := by decide +kernel

private def box17463_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_3_gram3_run0.bind (run row17463Orientation.signs 21 0xb9769785b6a4b694b983b3a2b382756287b1b9719871a3216590654021307120321064ba71b821a85097))).map Grid.toRows)
private def box17463_3_gram3_run32 : Option (Grid 12) := box17463_3_gram3_run32Rows.map Grid.ofRows
private theorem box17463_3_gram3_run32_eq : (box17463_3_gram3_run0.bind (run row17463Orientation.signs 21 0xb9769785b6a4b694b983b3a2b382756287b1b9719871a3216590654021307120321064ba71b821a85097)) = box17463_3_gram3_run32 := by decide +kernel

private theorem box17463_3_gram3_run : box17463_3_gram1_right.bind (run row17463Orientation.signs 53 0xb9769785b6a4b694b983b3a2b382756287b1b9719871a3216590654021307120321064ba71b821a850974097b27682a58795b6a4b1a49174b9839143a3b2b6a270a260a250a2b382a182a0414031b321432121307120321074ba64ba42ba21a8b6a7b2a7409797a6a276) = box17463_3_gram3_run32 :=
  run_from_eq row17463Orientation.signs 32 21 0xb9769785b6a4b694b983b3a2b382756287b1b9719871a3216590654021307120321064ba71b821a850974097b27682a58795b6a4b1a49174b9839143a3b2b6a270a260a250a2b382a182a0414031b321432121307120321074ba64ba42ba21a8b6a7b2a7409797a6a276 box17463_3_gram3_run0_eq (box17463_3_gram3_run32_eq)

def box17463_3_gram3 : Tree 12 := .close 53 0xb9769785b6a4b694b983b3a2b382756287b1b9719871a3216590654021307120321064ba71b821a850974097b27682a58795b6a4b1a49174b9839143a3b2b6a270a260a250a2b382a182a0414031b321432121307120321074ba64ba42ba21a8b6a7b2a7409797a6a276
private theorem box17463_3_gram3_checked : box17463_3_gram3.checkToFrom row17463Orientation.signs (fun _ => false) box17463_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box17463_3_gram3_run (by decide +kernel)

def box17463_3_gram1 : Tree 12 := .split 22 0xa041403143104031431040314310409797a6a096a9859871a0414031431071b8409797a68795a985a9649871 7 10 (-174700189261097) box17463_3_gram2 box17463_3_gram3
private theorem box17463_3_gram1_checked : box17463_3_gram1.checkToFrom row17463Orientation.signs (fun _ => false) box17463_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box17463_3_gram1_run box17463_3_gram1_left_eq box17463_3_gram1_right_eq box17463_3_gram2_checked box17463_3_gram3_checked

private def box17463_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_3_gram0_right.bind (run row17463Orientation.signs 6 0xba76b6a464bab6a7a7b6b6a4))).map Grid.toRows)
private def box17463_3_gram4_run0 : Option (Grid 12) := box17463_3_gram4_run0Rows.map Grid.ofRows
private theorem box17463_3_gram4_run0_eq : (box17463_3_gram0_right.bind (run row17463Orientation.signs 6 0xba76b6a464bab6a7a7b6b6a4)) = box17463_3_gram4_run0 := by decide +kernel

private theorem box17463_3_gram4_run : box17463_3_gram0_right.bind (run row17463Orientation.signs 6 0xba76b6a464bab6a7a7b6b6a4) = box17463_3_gram4_run0 :=
  box17463_3_gram4_run0_eq

def box17463_3_gram4 : Tree 12 := .close 6 0xba76b6a464bab6a7a7b6b6a4
private theorem box17463_3_gram4_checked : box17463_3_gram4.checkToFrom row17463Orientation.signs (fun _ => false) box17463_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box17463_3_gram4_run (by decide +kernel)

def box17463_3_gram0 : Tree 12 := .split 35 0x64ba71b88795b6a487b19871712064ba87b1914387b2a1824321213071203210b276b6a47094b6742130321064bab6a4b67440312130321064ba42ba21a871b4b6a24391b281 7 10 (-142287572221285) box17463_3_gram1 box17463_3_gram4
private theorem box17463_3_gram0_checked : box17463_3_gram0.checkToFrom row17463Orientation.signs (fun _ => false) box17463_3_start = true :=
  Tree.checkToFrom_split_eq box17463_3_gram0_run box17463_3_gram0_left_eq box17463_3_gram0_right_eq box17463_3_gram1_checked box17463_3_gram4_checked

def box17463_3 : CoherenceTree 12 := .box box17463_3_gram0

theorem box17463_3_checked : box17463_3.withAngles row17463Pattern row17463Orientation.signs row17463Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17463Pattern) (s := row17463Orientation.signs) (cuts := row17463Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box17463_3_gram0)
    box17463_3_start_eq box17463_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
