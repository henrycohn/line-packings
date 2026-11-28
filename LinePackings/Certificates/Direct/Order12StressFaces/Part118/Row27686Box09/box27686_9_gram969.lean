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
private def box27686_9_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram968_left.bind (run row27686Orientation.signs 3 0x954154717031))).map Grid.toRows)
private def box27686_9_gram969_run0 : Option (Grid 12) := box27686_9_gram969_run0Rows.map Grid.ofRows
private theorem box27686_9_gram969_run0_eq : (box27686_9_gram968_left.bind (run row27686Orientation.signs 3 0x954154717031)) = box27686_9_gram969_run0 := by decide +kernel

private theorem box27686_9_gram969_run : box27686_9_gram968_left.bind (run row27686Orientation.signs 3 0x954154717031) = box27686_9_gram969_run0 :=
  box27686_9_gram969_run0_eq

private def box27686_9_gram969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram969_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
private def box27686_9_gram969_left : Option (Grid 12) := box27686_9_gram969_leftRows.map Grid.ofRows
private theorem box27686_9_gram969_left_eq : splitChild? row27686Orientation.signs box27686_9_gram969_run0 0 0 1 10 (135438415910916) false = box27686_9_gram969_left := by decide +kernel

private def box27686_9_gram969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram969_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
private def box27686_9_gram969_right : Option (Grid 12) := box27686_9_gram969_rightRows.map Grid.ofRows
private theorem box27686_9_gram969_right_eq : splitChild? row27686Orientation.signs box27686_9_gram969_run0 0 0 1 10 (135438415910916) true = box27686_9_gram969_right := by decide +kernel

private def box27686_9_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram969_left.bind (run row27686Orientation.signs 6 0xa05143a7507375a1a471a371))).map Grid.toRows)
private def box27686_9_gram970_run0 : Option (Grid 12) := box27686_9_gram970_run0Rows.map Grid.ofRows
private theorem box27686_9_gram970_run0_eq : (box27686_9_gram969_left.bind (run row27686Orientation.signs 6 0xa05143a7507375a1a471a371)) = box27686_9_gram970_run0 := by decide +kernel

private theorem box27686_9_gram970_run : box27686_9_gram969_left.bind (run row27686Orientation.signs 6 0xa05143a7507375a1a471a371) = box27686_9_gram970_run0 :=
  box27686_9_gram970_run0_eq

private def box27686_9_gram970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram970_run0 0 0 3 7 (97315743676151) false).map Grid.toRows)
private def box27686_9_gram970_left : Option (Grid 12) := box27686_9_gram970_leftRows.map Grid.ofRows
private theorem box27686_9_gram970_left_eq : splitChild? row27686Orientation.signs box27686_9_gram970_run0 0 0 3 7 (97315743676151) false = box27686_9_gram970_left := by decide +kernel

private def box27686_9_gram970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram970_run0 0 0 3 7 (97315743676151) true).map Grid.toRows)
private def box27686_9_gram970_right : Option (Grid 12) := box27686_9_gram970_rightRows.map Grid.ofRows
private theorem box27686_9_gram970_right_eq : splitChild? row27686Orientation.signs box27686_9_gram970_run0 0 0 3 7 (97315743676151) true = box27686_9_gram970_right := by decide +kernel

private def box27686_9_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram970_left.bind (run row27686Orientation.signs 5 0x4031923043a7a3714371))).map Grid.toRows)
private def box27686_9_gram971_run0 : Option (Grid 12) := box27686_9_gram971_run0Rows.map Grid.ofRows
private theorem box27686_9_gram971_run0_eq : (box27686_9_gram970_left.bind (run row27686Orientation.signs 5 0x4031923043a7a3714371)) = box27686_9_gram971_run0 := by decide +kernel

private theorem box27686_9_gram971_run : box27686_9_gram970_left.bind (run row27686Orientation.signs 5 0x4031923043a7a3714371) = box27686_9_gram971_run0 :=
  box27686_9_gram971_run0_eq

private def box27686_9_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram971_run0 0 0 1 7 (-53542328021615) false).map Grid.toRows)
private def box27686_9_gram971_left : Option (Grid 12) := box27686_9_gram971_leftRows.map Grid.ofRows
private theorem box27686_9_gram971_left_eq : splitChild? row27686Orientation.signs box27686_9_gram971_run0 0 0 1 7 (-53542328021615) false = box27686_9_gram971_left := by decide +kernel

private def box27686_9_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram971_run0 0 0 1 7 (-53542328021615) true).map Grid.toRows)
private def box27686_9_gram971_right : Option (Grid 12) := box27686_9_gram971_rightRows.map Grid.ofRows
private theorem box27686_9_gram971_right_eq : splitChild? row27686Orientation.signs box27686_9_gram971_run0 0 0 1 7 (-53542328021615) true = box27686_9_gram971_right := by decide +kernel

private def box27686_9_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram971_left.bind (run row27686Orientation.signs 32 0xb795b753b792b562b281957192718271973192a0a9802180b19882a7b265b18491749783807387a1b571874184909840b198b18481939173b78184718741903184a084909840b1989174b7939783b183807387a190319840b3988193917384a0984091749783807387a184a084938193807387a198a08193a273527380735371403198a03270a940984084a787a380a3a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_9_gram972_run0 : Option (Grid 12) := box27686_9_gram972_run0Rows.map Grid.ofRows
private theorem box27686_9_gram972_run0_eq : (box27686_9_gram971_left.bind (run row27686Orientation.signs 32 0xb795b753b792b562b281957192718271973192a0a9802180b19882a7b265b18491749783807387a1b571874184909840b198b18481939173b78184718741903184a084909840b1989174b7939783b183807387a190319840b3988193917384a0984091749783807387a184a084938193807387a198a08193a273527380735371403198a03270a940984084a787a380a3a073914375a1a471a37143717031)) = box27686_9_gram972_run0 := by decide +kernel

private def box27686_9_gram972_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram972_run0.bind (run row27686Orientation.signs 32 0xb795b753b792b562b281957192718271973192a0a9802180b19882a7b265b18491749783807387a1b571874184909840b198b18481939173b78184718741903184a084909840b1989174b7939783b183807387a190319840b39881939173))).map Grid.toRows)
private def box27686_9_gram972_run32 : Option (Grid 12) := box27686_9_gram972_run32Rows.map Grid.ofRows
private theorem box27686_9_gram972_run32_eq : (box27686_9_gram972_run0.bind (run row27686Orientation.signs 32 0xb795b753b792b562b281957192718271973192a0a9802180b19882a7b265b18491749783807387a1b571874184909840b198b18481939173b78184718741903184a084909840b1989174b7939783b183807387a190319840b39881939173)) = box27686_9_gram972_run32 := by decide +kernel

private def box27686_9_gram972_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram972_run32.bind (run row27686Orientation.signs 15 0xb795b753b792b562b281957192718271973192a0a9802180b19882a7b265))).map Grid.toRows)
private def box27686_9_gram972_run64 : Option (Grid 12) := box27686_9_gram972_run64Rows.map Grid.ofRows
private theorem box27686_9_gram972_run64_eq : (box27686_9_gram972_run32.bind (run row27686Orientation.signs 15 0xb795b753b792b562b281957192718271973192a0a9802180b19882a7b265)) = box27686_9_gram972_run64 := by decide +kernel

private theorem box27686_9_gram972_run : box27686_9_gram971_left.bind (run row27686Orientation.signs 79 0xb795b753b792b562b281957192718271973192a0a9802180b19882a7b265b18491749783807387a1b571874184909840b198b18481939173b78184718741903184a084909840b1989174b7939783b183807387a190319840b3988193917384a0984091749783807387a184a084938193807387a198a08193a273527380735371403198a03270a940984084a787a380a3a073914375a1a471a37143717031) = box27686_9_gram972_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0xb795b753b792b562b281957192718271973192a0a9802180b19882a7b265b18491749783807387a1b571874184909840b198b18481939173b78184718741903184a084909840b1989174b7939783b183807387a190319840b3988193917384a0984091749783807387a184a084938193807387a198a08193a273527380735371403198a03270a940984084a787a380a3a073914375a1a471a37143717031 box27686_9_gram972_run0_eq (run_from_eq row27686Orientation.signs 32 15 0xb795b753b792b562b281957192718271973192a0a9802180b19882a7b265b18491749783807387a1b571874184909840b198b18481939173b78184718741903184a084909840b1989174b7939783b183807387a190319840b39881939173 box27686_9_gram972_run32_eq (box27686_9_gram972_run64_eq))

def box27686_9_gram972 : Tree 12 := .close 79 0xb795b753b792b562b281957192718271973192a0a9802180b19882a7b265b18491749783807387a1b571874184909840b198b18481939173b78184718741903184a084909840b1989174b7939783b183807387a190319840b3988193917384a0984091749783807387a184a084938193807387a198a08193a273527380735371403198a03270a940984084a787a380a3a073914375a1a471a37143717031
private theorem box27686_9_gram972_checked : box27686_9_gram972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram971_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram972_run (by decide +kernel)

private def box27686_9_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram971_right.bind (run row27686Orientation.signs 19 0x8493819384a0984080739143403184a0327084a743a787a380a3a073a072a471a37143717031))).map Grid.toRows)
private def box27686_9_gram973_run0 : Option (Grid 12) := box27686_9_gram973_run0Rows.map Grid.ofRows
private theorem box27686_9_gram973_run0_eq : (box27686_9_gram971_right.bind (run row27686Orientation.signs 19 0x8493819384a0984080739143403184a0327084a743a787a380a3a073a072a471a37143717031)) = box27686_9_gram973_run0 := by decide +kernel

private theorem box27686_9_gram973_run : box27686_9_gram971_right.bind (run row27686Orientation.signs 19 0x8493819384a0984080739143403184a0327084a743a787a380a3a073a072a471a37143717031) = box27686_9_gram973_run0 :=
  box27686_9_gram973_run0_eq

private def box27686_9_gram973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram973_run0 0 0 1 10 (123738974783873) false).map Grid.toRows)
private def box27686_9_gram973_left : Option (Grid 12) := box27686_9_gram973_leftRows.map Grid.ofRows
private theorem box27686_9_gram973_left_eq : splitChild? row27686Orientation.signs box27686_9_gram973_run0 0 0 1 10 (123738974783873) false = box27686_9_gram973_left := by decide +kernel

private def box27686_9_gram973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram973_run0 0 0 1 10 (123738974783873) true).map Grid.toRows)
private def box27686_9_gram973_right : Option (Grid 12) := box27686_9_gram973_rightRows.map Grid.ofRows
private theorem box27686_9_gram973_right_eq : splitChild? row27686Orientation.signs box27686_9_gram973_run0 0 0 1 10 (123738974783873) true = box27686_9_gram973_right := by decide +kernel

private def box27686_9_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram973_left.bind (run row27686Orientation.signs 32 0x752121b882a7b297b19752b6b2658193b2739173b792b7818741973192a021a08490a980b398b597b2979174978382738073b79287a1b7819571a05187419031503192a08490a980a9409840b184b7938193b18352739173847153719731903184909840b39891749783a2738073984387a175a184a1a471a371))).map Grid.toRows)
private def box27686_9_gram974_run0 : Option (Grid 12) := box27686_9_gram974_run0Rows.map Grid.ofRows
private theorem box27686_9_gram974_run0_eq : (box27686_9_gram973_left.bind (run row27686Orientation.signs 32 0x752121b882a7b297b19752b6b2658193b2739173b792b7818741973192a021a08490a980b398b597b2979174978382738073b79287a1b7819571a05187419031503192a08490a980a9409840b184b7938193b18352739173847153719731903184909840b39891749783a2738073984387a175a184a1a471a371)) = box27686_9_gram974_run0 := by decide +kernel

private def box27686_9_gram974_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram974_run0.bind (run row27686Orientation.signs 29 0x752121b882a7b297b19752b6b2658193b2739173b792b7818741973192a021a08490a980b398b597b2979174978382738073b79287a1b7819571))).map Grid.toRows)
private def box27686_9_gram974_run32 : Option (Grid 12) := box27686_9_gram974_run32Rows.map Grid.ofRows
private theorem box27686_9_gram974_run32_eq : (box27686_9_gram974_run0.bind (run row27686Orientation.signs 29 0x752121b882a7b297b19752b6b2658193b2739173b792b7818741973192a021a08490a980b398b597b2979174978382738073b79287a1b7819571)) = box27686_9_gram974_run32 := by decide +kernel

private theorem box27686_9_gram974_run : box27686_9_gram973_left.bind (run row27686Orientation.signs 61 0x752121b882a7b297b19752b6b2658193b2739173b792b7818741973192a021a08490a980b398b597b2979174978382738073b79287a1b7819571a05187419031503192a08490a980a9409840b184b7938193b18352739173847153719731903184909840b39891749783a2738073984387a175a184a1a471a371) = box27686_9_gram974_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x752121b882a7b297b19752b6b2658193b2739173b792b7818741973192a021a08490a980b398b597b2979174978382738073b79287a1b7819571a05187419031503192a08490a980a9409840b184b7938193b18352739173847153719731903184909840b39891749783a2738073984387a175a184a1a471a371 box27686_9_gram974_run0_eq (box27686_9_gram974_run32_eq)

def box27686_9_gram974 : Tree 12 := .close 61 0x752121b882a7b297b19752b6b2658193b2739173b792b7818741973192a021a08490a980b398b597b2979174978382738073b79287a1b7819571a05187419031503192a08490a980a9409840b184b7938193b18352739173847153719731903184909840b39891749783a2738073984387a175a184a1a471a371
private theorem box27686_9_gram974_checked : box27686_9_gram974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram973_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram974_run (by decide +kernel)

private def box27686_9_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram973_right.bind (run row27686Orientation.signs 20 0x769287a1a051503192a0a9408193a2739143537143a732a761a5a9839783a07387a175a1a471a371))).map Grid.toRows)
private def box27686_9_gram975_run0 : Option (Grid 12) := box27686_9_gram975_run0Rows.map Grid.ofRows
private theorem box27686_9_gram975_run0_eq : (box27686_9_gram973_right.bind (run row27686Orientation.signs 20 0x769287a1a051503192a0a9408193a2739143537143a732a761a5a9839783a07387a175a1a471a371)) = box27686_9_gram975_run0 := by decide +kernel

private theorem box27686_9_gram975_run : box27686_9_gram973_right.bind (run row27686Orientation.signs 20 0x769287a1a051503192a0a9408193a2739143537143a732a761a5a9839783a07387a175a1a471a371) = box27686_9_gram975_run0 :=
  box27686_9_gram975_run0_eq

private def box27686_9_gram975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram975_run0 0 0 3 7 (91298003731872) false).map Grid.toRows)
private def box27686_9_gram975_left : Option (Grid 12) := box27686_9_gram975_leftRows.map Grid.ofRows
private theorem box27686_9_gram975_left_eq : splitChild? row27686Orientation.signs box27686_9_gram975_run0 0 0 3 7 (91298003731872) false = box27686_9_gram975_left := by decide +kernel

private def box27686_9_gram975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram975_run0 0 0 3 7 (91298003731872) true).map Grid.toRows)
private def box27686_9_gram975_right : Option (Grid 12) := box27686_9_gram975_rightRows.map Grid.ofRows
private theorem box27686_9_gram975_right_eq : splitChild? row27686Orientation.signs box27686_9_gram975_run0 0 0 3 7 (91298003731872) true = box27686_9_gram975_right := by decide +kernel

private def box27686_9_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram975_left.bind (run row27686Orientation.signs 32 0x8261213086b996b821a761758193a27382739843914376929672615287a19731862184a092a082a032a0a980a9409840213043a732a721a781939783a2735273807391439043a072a371437170313270))).map Grid.toRows)
private def box27686_9_gram976_run0 : Option (Grid 12) := box27686_9_gram976_run0Rows.map Grid.ofRows
private theorem box27686_9_gram976_run0_eq : (box27686_9_gram975_left.bind (run row27686Orientation.signs 32 0x8261213086b996b821a761758193a27382739843914376929672615287a19731862184a092a082a032a0a980a9409840213043a732a721a781939783a2735273807391439043a072a371437170313270)) = box27686_9_gram976_run0 := by decide +kernel

private def box27686_9_gram976_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram976_run0.bind (run row27686Orientation.signs 8 0x8261213086b996b821a761758193a273))).map Grid.toRows)
private def box27686_9_gram976_run32 : Option (Grid 12) := box27686_9_gram976_run32Rows.map Grid.ofRows
private theorem box27686_9_gram976_run32_eq : (box27686_9_gram976_run0.bind (run row27686Orientation.signs 8 0x8261213086b996b821a761758193a273)) = box27686_9_gram976_run32 := by decide +kernel

private theorem box27686_9_gram976_run : box27686_9_gram975_left.bind (run row27686Orientation.signs 40 0x8261213086b996b821a761758193a27382739843914376929672615287a19731862184a092a082a032a0a980a9409840213043a732a721a781939783a2735273807391439043a072a371437170313270) = box27686_9_gram976_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x8261213086b996b821a761758193a27382739843914376929672615287a19731862184a092a082a032a0a980a9409840213043a732a721a781939783a2735273807391439043a072a371437170313270 box27686_9_gram976_run0_eq (box27686_9_gram976_run32_eq)

def box27686_9_gram976 : Tree 12 := .close 40 0x8261213086b996b821a761758193a27382739843914376929672615287a19731862184a092a082a032a0a980a9409840213043a732a721a781939783a2735273807391439043a072a371437170313270
private theorem box27686_9_gram976_checked : box27686_9_gram976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram975_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram976_run (by decide +kernel)

private def box27686_9_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram975_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b821a761758193a27382739843914376929672615287a1862184a092a082a0a9803270a9409840213043a782a732a721a787a381939783a2735273a07380739143a072a3714371973170313270))).map Grid.toRows)
private def box27686_9_gram977_run0 : Option (Grid 12) := box27686_9_gram977_run0Rows.map Grid.ofRows
private theorem box27686_9_gram977_run0_eq : (box27686_9_gram975_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b821a761758193a27382739843914376929672615287a1862184a092a082a0a9803270a9409840213043a782a732a721a787a381939783a2735273a07380739143a072a3714371973170313270)) = box27686_9_gram977_run0 := by decide +kernel

private def box27686_9_gram977_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram977_run0.bind (run row27686Orientation.signs 15 0x608280726072768160818261862186b996b821a761758193a27382739843))).map Grid.toRows)
private def box27686_9_gram977_run32 : Option (Grid 12) := box27686_9_gram977_run32Rows.map Grid.ofRows
private theorem box27686_9_gram977_run32_eq : (box27686_9_gram977_run0.bind (run row27686Orientation.signs 15 0x608280726072768160818261862186b996b821a761758193a27382739843)) = box27686_9_gram977_run32 := by decide +kernel

private theorem box27686_9_gram977_run : box27686_9_gram975_right.bind (run row27686Orientation.signs 47 0x608280726072768160818261862186b996b821a761758193a27382739843914376929672615287a1862184a092a082a0a9803270a9409840213043a782a732a721a787a381939783a2735273a07380739143a072a3714371973170313270) = box27686_9_gram977_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x608280726072768160818261862186b996b821a761758193a27382739843914376929672615287a1862184a092a082a0a9803270a9409840213043a782a732a721a787a381939783a2735273a07380739143a072a3714371973170313270 box27686_9_gram977_run0_eq (box27686_9_gram977_run32_eq)

def box27686_9_gram977 : Tree 12 := .close 47 0x608280726072768160818261862186b996b821a761758193a27382739843914376929672615287a1862184a092a082a0a9803270a9409840213043a782a732a721a787a381939783a2735273a07380739143a072a3714371973170313270
private theorem box27686_9_gram977_checked : box27686_9_gram977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram975_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram977_run (by decide +kernel)

def box27686_9_gram975 : Tree 12 := .split 20 0x769287a1a051503192a0a9408193a2739143537143a732a761a5a9839783a07387a175a1a471a371 3 7 (91298003731872) box27686_9_gram976 box27686_9_gram977
private theorem box27686_9_gram975_checked : box27686_9_gram975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram973_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram975_run box27686_9_gram975_left_eq box27686_9_gram975_right_eq box27686_9_gram976_checked box27686_9_gram977_checked

def box27686_9_gram973 : Tree 12 := .split 19 0x8493819384a0984080739143403184a0327084a743a787a380a3a073a072a471a37143717031 1 10 (123738974783873) box27686_9_gram974 box27686_9_gram975
private theorem box27686_9_gram973_checked : box27686_9_gram973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram971_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram973_run box27686_9_gram973_left_eq box27686_9_gram973_right_eq box27686_9_gram974_checked box27686_9_gram975_checked

def box27686_9_gram971 : Tree 12 := .split 5 0x4031923043a7a3714371 1 7 (-53542328021615) box27686_9_gram972 box27686_9_gram973
private theorem box27686_9_gram971_checked : box27686_9_gram971.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram970_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram971_run box27686_9_gram971_left_eq box27686_9_gram971_right_eq box27686_9_gram972_checked box27686_9_gram973_checked

private def box27686_9_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram970_right.bind (run row27686Orientation.signs 3 0x4031923043a7))).map Grid.toRows)
private def box27686_9_gram978_run0 : Option (Grid 12) := box27686_9_gram978_run0Rows.map Grid.ofRows
private theorem box27686_9_gram978_run0_eq : (box27686_9_gram970_right.bind (run row27686Orientation.signs 3 0x4031923043a7)) = box27686_9_gram978_run0 := by decide +kernel

private theorem box27686_9_gram978_run : box27686_9_gram970_right.bind (run row27686Orientation.signs 3 0x4031923043a7) = box27686_9_gram978_run0 :=
  box27686_9_gram978_run0_eq

private def box27686_9_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram978_run0 0 0 1 7 (-53542328021615) false).map Grid.toRows)
private def box27686_9_gram978_left : Option (Grid 12) := box27686_9_gram978_leftRows.map Grid.ofRows
private theorem box27686_9_gram978_left_eq : splitChild? row27686Orientation.signs box27686_9_gram978_run0 0 0 1 7 (-53542328021615) false = box27686_9_gram978_left := by decide +kernel

private def box27686_9_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram978_run0 0 0 1 7 (-53542328021615) true).map Grid.toRows)
private def box27686_9_gram978_right : Option (Grid 12) := box27686_9_gram978_rightRows.map Grid.ofRows
private theorem box27686_9_gram978_right_eq : splitChild? row27686Orientation.signs box27686_9_gram978_run0 0 0 1 7 (-53542328021615) true = box27686_9_gram978_right := by decide +kernel

private def box27686_9_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram978_left.bind (run row27686Orientation.signs 27 0x804384a0804384a03270819380737051403198a0a94084a587a38573a273a07380735073914375a1a4715471a3716371437175317031))).map Grid.toRows)
private def box27686_9_gram979_run0 : Option (Grid 12) := box27686_9_gram979_run0Rows.map Grid.ofRows
private theorem box27686_9_gram979_run0_eq : (box27686_9_gram978_left.bind (run row27686Orientation.signs 27 0x804384a0804384a03270819380737051403198a0a94084a587a38573a273a07380735073914375a1a4715471a3716371437175317031)) = box27686_9_gram979_run0 := by decide +kernel

private theorem box27686_9_gram979_run : box27686_9_gram978_left.bind (run row27686Orientation.signs 27 0x804384a0804384a03270819380737051403198a0a94084a587a38573a273a07380735073914375a1a4715471a3716371437175317031) = box27686_9_gram979_run0 :=
  box27686_9_gram979_run0_eq

private def box27686_9_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram979_run0 0 0 1 10 (123738974783873) false).map Grid.toRows)
private def box27686_9_gram979_left : Option (Grid 12) := box27686_9_gram979_leftRows.map Grid.ofRows
private theorem box27686_9_gram979_left_eq : splitChild? row27686Orientation.signs box27686_9_gram979_run0 0 0 1 10 (123738974783873) false = box27686_9_gram979_left := by decide +kernel

private def box27686_9_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram979_run0 0 0 1 10 (123738974783873) true).map Grid.toRows)
private def box27686_9_gram979_right : Option (Grid 12) := box27686_9_gram979_rightRows.map Grid.ofRows
private theorem box27686_9_gram979_right_eq : splitChild? row27686Orientation.signs box27686_9_gram979_run0 0 0 1 10 (123738974783873) true = box27686_9_gram979_right := by decide +kernel

private def box27686_9_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram979_left.bind (run row27686Orientation.signs 11 0x91848193917384a0849091749783807387a1a471a051))).map Grid.toRows)
private def box27686_9_gram980_run0 : Option (Grid 12) := box27686_9_gram980_run0Rows.map Grid.ofRows
private theorem box27686_9_gram980_run0_eq : (box27686_9_gram979_left.bind (run row27686Orientation.signs 11 0x91848193917384a0849091749783807387a1a471a051)) = box27686_9_gram980_run0 := by decide +kernel

private theorem box27686_9_gram980_run : box27686_9_gram979_left.bind (run row27686Orientation.signs 11 0x91848193917384a0849091749783807387a1a471a051) = box27686_9_gram980_run0 :=
  box27686_9_gram980_run0_eq

def box27686_9_gram980 : Tree 12 := .close 11 0x91848193917384a0849091749783807387a1a471a051
private theorem box27686_9_gram980_checked : box27686_9_gram980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram979_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram980_run (by decide +kernel)

private def box27686_9_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram979_right.bind (run row27686Orientation.signs 32 0x218686756175762182a02130861086b996b861a596a381938573a653765391438043635287a1a35143518741862184a082a03270a9409840632043a784938193527391438043607254715371a271a451705154314031602184a0213043a732a761a5a675a073807387a175a1a471a371a05187a0))).map Grid.toRows)
private def box27686_9_gram981_run0 : Option (Grid 12) := box27686_9_gram981_run0Rows.map Grid.ofRows
private theorem box27686_9_gram981_run0_eq : (box27686_9_gram979_right.bind (run row27686Orientation.signs 32 0x218686756175762182a02130861086b996b861a596a381938573a653765391438043635287a1a35143518741862184a082a03270a9409840632043a784938193527391438043607254715371a271a451705154314031602184a0213043a732a761a5a675a073807387a175a1a471a371a05187a0)) = box27686_9_gram981_run0 := by decide +kernel

private def box27686_9_gram981_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram981_run0.bind (run row27686Orientation.signs 26 0x218686756175762182a02130861086b996b861a596a381938573a653765391438043635287a1a35143518741862184a082a03270))).map Grid.toRows)
private def box27686_9_gram981_run32 : Option (Grid 12) := box27686_9_gram981_run32Rows.map Grid.ofRows
private theorem box27686_9_gram981_run32_eq : (box27686_9_gram981_run0.bind (run row27686Orientation.signs 26 0x218686756175762182a02130861086b996b861a596a381938573a653765391438043635287a1a35143518741862184a082a03270)) = box27686_9_gram981_run32 := by decide +kernel

private theorem box27686_9_gram981_run : box27686_9_gram979_right.bind (run row27686Orientation.signs 58 0x218686756175762182a02130861086b996b861a596a381938573a653765391438043635287a1a35143518741862184a082a03270a9409840632043a784938193527391438043607254715371a271a451705154314031602184a0213043a732a761a5a675a073807387a175a1a471a371a05187a0) = box27686_9_gram981_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x218686756175762182a02130861086b996b861a596a381938573a653765391438043635287a1a35143518741862184a082a03270a9409840632043a784938193527391438043607254715371a271a451705154314031602184a0213043a732a761a5a675a073807387a175a1a471a371a05187a0 box27686_9_gram981_run0_eq (box27686_9_gram981_run32_eq)

def box27686_9_gram981 : Tree 12 := .close 58 0x218686756175762182a02130861086b996b861a596a381938573a653765391438043635287a1a35143518741862184a082a03270a9409840632043a784938193527391438043607254715371a271a451705154314031602184a0213043a732a761a5a675a073807387a175a1a471a371a05187a0
private theorem box27686_9_gram981_checked : box27686_9_gram981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram979_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram981_run (by decide +kernel)

def box27686_9_gram979 : Tree 12 := .split 27 0x804384a0804384a03270819380737051403198a0a94084a587a38573a273a07380735073914375a1a4715471a3716371437175317031 1 10 (123738974783873) box27686_9_gram980 box27686_9_gram981
private theorem box27686_9_gram979_checked : box27686_9_gram979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram978_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram979_run box27686_9_gram979_left_eq box27686_9_gram979_right_eq box27686_9_gram980_checked box27686_9_gram981_checked

private def box27686_9_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram978_right.bind (run row27686Orientation.signs 23 0x8193984021308493807391435371403184a03270984084a743a732a787a3a273a073807375a1a471a37143717031))).map Grid.toRows)
private def box27686_9_gram982_run0 : Option (Grid 12) := box27686_9_gram982_run0Rows.map Grid.ofRows
private theorem box27686_9_gram982_run0_eq : (box27686_9_gram978_right.bind (run row27686Orientation.signs 23 0x8193984021308493807391435371403184a03270984084a743a732a787a3a273a073807375a1a471a37143717031)) = box27686_9_gram982_run0 := by decide +kernel

private theorem box27686_9_gram982_run : box27686_9_gram978_right.bind (run row27686Orientation.signs 23 0x8193984021308493807391435371403184a03270984084a743a732a787a3a273a073807375a1a471a37143717031) = box27686_9_gram982_run0 :=
  box27686_9_gram982_run0_eq

private def box27686_9_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram982_run0 0 0 1 10 (123738974783873) false).map Grid.toRows)
private def box27686_9_gram982_left : Option (Grid 12) := box27686_9_gram982_leftRows.map Grid.ofRows
private theorem box27686_9_gram982_left_eq : splitChild? row27686Orientation.signs box27686_9_gram982_run0 0 0 1 10 (123738974783873) false = box27686_9_gram982_left := by decide +kernel

private def box27686_9_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram982_run0 0 0 1 10 (123738974783873) true).map Grid.toRows)
private def box27686_9_gram982_right : Option (Grid 12) := box27686_9_gram982_rightRows.map Grid.ofRows
private theorem box27686_9_gram982_right_eq : splitChild? row27686Orientation.signs box27686_9_gram982_run0 0 0 1 10 (123738974783873) true = box27686_9_gram982_right := by decide +kernel

private def box27686_9_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram982_left.bind (run row27686Orientation.signs 32 0xb065b09460848673b5738073b4536453b792769296726472b5626352605287a1b4816481b281408182719731903184a092a042a08490a98086b963b9b398b19882a7b297b19752b6b785b2659174b2a39783857381738073b7929672637287a185a1ba81408185718731903192a08490a9809840b398b198b597b19781939173b7927692b7819571a27187419731903184a092a08490a980a94098402130b1849174b7939783b183807387a1a051503184a084903270b398819352739843547153717051403184a043a791749783b083a073807387a175a1a471a371a271a051))).map Grid.toRows)
private def box27686_9_gram983_run0 : Option (Grid 12) := box27686_9_gram983_run0Rows.map Grid.ofRows
private theorem box27686_9_gram983_run0_eq : (box27686_9_gram982_left.bind (run row27686Orientation.signs 32 0xb065b09460848673b5738073b4536453b792769296726472b5626352605287a1b4816481b281408182719731903184a092a042a08490a98086b963b9b398b19882a7b297b19752b6b785b2659174b2a39783857381738073b7929672637287a185a1ba81408185718731903192a08490a9809840b398b198b597b19781939173b7927692b7819571a27187419731903184a092a08490a980a94098402130b1849174b7939783b183807387a1a051503184a084903270b398819352739843547153717051403184a043a791749783b083a073807387a175a1a471a371a271a051)) = box27686_9_gram983_run0 := by decide +kernel

private def box27686_9_gram983_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram983_run0.bind (run row27686Orientation.signs 32 0xb065b09460848673b5738073b4536453b792769296726472b5626352605287a1b4816481b281408182719731903184a092a042a08490a98086b963b9b398b19882a7b297b19752b6b785b2659174b2a39783857381738073b7929672637287a185a1ba81408185718731903192a08490a9809840b398b198b597b19781939173b7927692b7819571a27187419731903184a092a08490a980a94098402130b184))).map Grid.toRows)
private def box27686_9_gram983_run32 : Option (Grid 12) := box27686_9_gram983_run32Rows.map Grid.ofRows
private theorem box27686_9_gram983_run32_eq : (box27686_9_gram983_run0.bind (run row27686Orientation.signs 32 0xb065b09460848673b5738073b4536453b792769296726472b5626352605287a1b4816481b281408182719731903184a092a042a08490a98086b963b9b398b19882a7b297b19752b6b785b2659174b2a39783857381738073b7929672637287a185a1ba81408185718731903192a08490a9809840b398b198b597b19781939173b7927692b7819571a27187419731903184a092a08490a980a94098402130b184)) = box27686_9_gram983_run32 := by decide +kernel

private def box27686_9_gram983_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram983_run32.bind (run row27686Orientation.signs 32 0xb065b09460848673b5738073b4536453b792769296726472b5626352605287a1b4816481b281408182719731903184a092a042a08490a98086b963b9b398b19882a7b297b19752b6b785b2659174b2a39783857381738073b7929672637287a1))).map Grid.toRows)
private def box27686_9_gram983_run64 : Option (Grid 12) := box27686_9_gram983_run64Rows.map Grid.ofRows
private theorem box27686_9_gram983_run64_eq : (box27686_9_gram983_run32.bind (run row27686Orientation.signs 32 0xb065b09460848673b5738073b4536453b792769296726472b5626352605287a1b4816481b281408182719731903184a092a042a08490a98086b963b9b398b19882a7b297b19752b6b785b2659174b2a39783857381738073b7929672637287a1)) = box27686_9_gram983_run64 := by decide +kernel

private def box27686_9_gram983_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram983_run64.bind (run row27686Orientation.signs 16 0xb065b09460848673b5738073b4536453b792769296726472b5626352605287a1))).map Grid.toRows)
private def box27686_9_gram983_run96 : Option (Grid 12) := box27686_9_gram983_run96Rows.map Grid.ofRows
private theorem box27686_9_gram983_run96_eq : (box27686_9_gram983_run64.bind (run row27686Orientation.signs 16 0xb065b09460848673b5738073b4536453b792769296726472b5626352605287a1)) = box27686_9_gram983_run96 := by decide +kernel

private theorem box27686_9_gram983_run : box27686_9_gram982_left.bind (run row27686Orientation.signs 112 0xb065b09460848673b5738073b4536453b792769296726472b5626352605287a1b4816481b281408182719731903184a092a042a08490a98086b963b9b398b19882a7b297b19752b6b785b2659174b2a39783857381738073b7929672637287a185a1ba81408185718731903192a08490a9809840b398b198b597b19781939173b7927692b7819571a27187419731903184a092a08490a980a94098402130b1849174b7939783b183807387a1a051503184a084903270b398819352739843547153717051403184a043a791749783b083a073807387a175a1a471a371a271a051) = box27686_9_gram983_run96 :=
  run_from_eq row27686Orientation.signs 32 80 0xb065b09460848673b5738073b4536453b792769296726472b5626352605287a1b4816481b281408182719731903184a092a042a08490a98086b963b9b398b19882a7b297b19752b6b785b2659174b2a39783857381738073b7929672637287a185a1ba81408185718731903192a08490a9809840b398b198b597b19781939173b7927692b7819571a27187419731903184a092a08490a980a94098402130b1849174b7939783b183807387a1a051503184a084903270b398819352739843547153717051403184a043a791749783b083a073807387a175a1a471a371a271a051 box27686_9_gram983_run0_eq (run_from_eq row27686Orientation.signs 32 48 0xb065b09460848673b5738073b4536453b792769296726472b5626352605287a1b4816481b281408182719731903184a092a042a08490a98086b963b9b398b19882a7b297b19752b6b785b2659174b2a39783857381738073b7929672637287a185a1ba81408185718731903192a08490a9809840b398b198b597b19781939173b7927692b7819571a27187419731903184a092a08490a980a94098402130b184 box27686_9_gram983_run32_eq (run_from_eq row27686Orientation.signs 32 16 0xb065b09460848673b5738073b4536453b792769296726472b5626352605287a1b4816481b281408182719731903184a092a042a08490a98086b963b9b398b19882a7b297b19752b6b785b2659174b2a39783857381738073b7929672637287a1 box27686_9_gram983_run64_eq (box27686_9_gram983_run96_eq)))

def box27686_9_gram983 : Tree 12 := .close 112 0xb065b09460848673b5738073b4536453b792769296726472b5626352605287a1b4816481b281408182719731903184a092a042a08490a98086b963b9b398b19882a7b297b19752b6b785b2659174b2a39783857381738073b7929672637287a185a1ba81408185718731903192a08490a9809840b398b198b597b19781939173b7927692b7819571a27187419731903184a092a08490a980a94098402130b1849174b7939783b183807387a1a051503184a084903270b398819352739843547153717051403184a043a791749783b083a073807387a175a1a471a371a271a051
private theorem box27686_9_gram983_checked : box27686_9_gram983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram982_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram983_run (by decide +kernel)

private def box27686_9_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram982_right.bind (run row27686Orientation.signs 32 0xa1828132a271827182612130321086b996b832a721a796a561a598a387a3a983a3729571a271a6218621a32182a0a94098402130321021a797539543a072615252a1957154715371a271705184a0213032a721a75273a0738073975387a175a1a471a371a271))).map Grid.toRows)
private def box27686_9_gram984_run0 : Option (Grid 12) := box27686_9_gram984_run0Rows.map Grid.ofRows
private theorem box27686_9_gram984_run0_eq : (box27686_9_gram982_right.bind (run row27686Orientation.signs 32 0xa1828132a271827182612130321086b996b832a721a796a561a598a387a3a983a3729571a271a6218621a32182a0a94098402130321021a797539543a072615252a1957154715371a271705184a0213032a721a75273a0738073975387a175a1a471a371a271)) = box27686_9_gram984_run0 := by decide +kernel

private def box27686_9_gram984_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram984_run0.bind (run row27686Orientation.signs 19 0xa1828132a271827182612130321086b996b832a721a796a561a598a387a3a983a3729571a271))).map Grid.toRows)
private def box27686_9_gram984_run32 : Option (Grid 12) := box27686_9_gram984_run32Rows.map Grid.ofRows
private theorem box27686_9_gram984_run32_eq : (box27686_9_gram984_run0.bind (run row27686Orientation.signs 19 0xa1828132a271827182612130321086b996b832a721a796a561a598a387a3a983a3729571a271)) = box27686_9_gram984_run32 := by decide +kernel

private theorem box27686_9_gram984_run : box27686_9_gram982_right.bind (run row27686Orientation.signs 51 0xa1828132a271827182612130321086b996b832a721a796a561a598a387a3a983a3729571a271a6218621a32182a0a94098402130321021a797539543a072615252a1957154715371a271705184a0213032a721a75273a0738073975387a175a1a471a371a271) = box27686_9_gram984_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xa1828132a271827182612130321086b996b832a721a796a561a598a387a3a983a3729571a271a6218621a32182a0a94098402130321021a797539543a072615252a1957154715371a271705184a0213032a721a75273a0738073975387a175a1a471a371a271 box27686_9_gram984_run0_eq (box27686_9_gram984_run32_eq)

def box27686_9_gram984 : Tree 12 := .close 51 0xa1828132a271827182612130321086b996b832a721a796a561a598a387a3a983a3729571a271a6218621a32182a0a94098402130321021a797539543a072615252a1957154715371a271705184a0213032a721a75273a0738073975387a175a1a471a371a271
private theorem box27686_9_gram984_checked : box27686_9_gram984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram982_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram984_run (by decide +kernel)

def box27686_9_gram982 : Tree 12 := .split 23 0x8193984021308493807391435371403184a03270984084a743a732a787a3a273a073807375a1a471a37143717031 1 10 (123738974783873) box27686_9_gram983 box27686_9_gram984
private theorem box27686_9_gram982_checked : box27686_9_gram982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram978_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram982_run box27686_9_gram982_left_eq box27686_9_gram982_right_eq box27686_9_gram983_checked box27686_9_gram984_checked

def box27686_9_gram978 : Tree 12 := .split 3 0x4031923043a7 1 7 (-53542328021615) box27686_9_gram979 box27686_9_gram982
private theorem box27686_9_gram978_checked : box27686_9_gram978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram970_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram978_run box27686_9_gram978_left_eq box27686_9_gram978_right_eq box27686_9_gram979_checked box27686_9_gram982_checked

def box27686_9_gram970 : Tree 12 := .split 6 0xa05143a7507375a1a471a371 3 7 (97315743676151) box27686_9_gram971 box27686_9_gram978
private theorem box27686_9_gram970_checked : box27686_9_gram970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram969_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram970_run box27686_9_gram970_left_eq box27686_9_gram970_right_eq box27686_9_gram971_checked box27686_9_gram978_checked

private def box27686_9_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram969_right.bind (run row27686Orientation.signs 4 0x705161a5507375a1))).map Grid.toRows)
private def box27686_9_gram985_run0 : Option (Grid 12) := box27686_9_gram985_run0Rows.map Grid.ofRows
private theorem box27686_9_gram985_run0_eq : (box27686_9_gram969_right.bind (run row27686Orientation.signs 4 0x705161a5507375a1)) = box27686_9_gram985_run0 := by decide +kernel

private theorem box27686_9_gram985_run : box27686_9_gram969_right.bind (run row27686Orientation.signs 4 0x705161a5507375a1) = box27686_9_gram985_run0 :=
  box27686_9_gram985_run0_eq

private def box27686_9_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram985_run0 0 0 3 7 (97315743676151) false).map Grid.toRows)
private def box27686_9_gram985_left : Option (Grid 12) := box27686_9_gram985_leftRows.map Grid.ofRows
private theorem box27686_9_gram985_left_eq : splitChild? row27686Orientation.signs box27686_9_gram985_run0 0 0 3 7 (97315743676151) false = box27686_9_gram985_left := by decide +kernel

private def box27686_9_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram985_run0 0 0 3 7 (97315743676151) true).map Grid.toRows)
private def box27686_9_gram985_right : Option (Grid 12) := box27686_9_gram985_rightRows.map Grid.ofRows
private theorem box27686_9_gram985_right_eq : splitChild? row27686Orientation.signs box27686_9_gram985_run0 0 0 3 7 (97315743676151) true = box27686_9_gram985_right := by decide +kernel

private def box27686_9_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram985_left.bind (run row27686Orientation.signs 1 0x3270))).map Grid.toRows)
private def box27686_9_gram986_run0 : Option (Grid 12) := box27686_9_gram986_run0Rows.map Grid.ofRows
private theorem box27686_9_gram986_run0_eq : (box27686_9_gram985_left.bind (run row27686Orientation.signs 1 0x3270)) = box27686_9_gram986_run0 := by decide +kernel

private theorem box27686_9_gram986_run : box27686_9_gram985_left.bind (run row27686Orientation.signs 1 0x3270) = box27686_9_gram986_run0 :=
  box27686_9_gram986_run0_eq

private def box27686_9_gram986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram986_run0 0 0 1 7 (-53542328021615) false).map Grid.toRows)
private def box27686_9_gram986_left : Option (Grid 12) := box27686_9_gram986_leftRows.map Grid.ofRows
private theorem box27686_9_gram986_left_eq : splitChild? row27686Orientation.signs box27686_9_gram986_run0 0 0 1 7 (-53542328021615) false = box27686_9_gram986_left := by decide +kernel

private def box27686_9_gram986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram986_run0 0 0 1 7 (-53542328021615) true).map Grid.toRows)
private def box27686_9_gram986_right : Option (Grid 12) := box27686_9_gram986_rightRows.map Grid.ofRows
private theorem box27686_9_gram986_right_eq : splitChild? row27686Orientation.signs box27686_9_gram986_run0 0 0 1 7 (-53542328021615) true = box27686_9_gram986_right := by decide +kernel

private def box27686_9_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram986_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a5a67196718671762186b961a59675a6719671762161a5a62161a5a621984061a5a62184a061a5a273a372a0515031a62197402130a27382739543a372957154715371a271974140313270213084a732a787a3a2738073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_9_gram987_run0 : Option (Grid 12) := box27686_9_gram987_run0Rows.map Grid.ofRows
private theorem box27686_9_gram987_run0_eq : (box27686_9_gram986_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a5a67196718671762186b961a59675a6719671762161a5a62161a5a621984061a5a62184a061a5a273a372a0515031a62197402130a27382739543a372957154715371a271974140313270213084a732a787a3a2738073914375a1a471a37143717031)) = box27686_9_gram987_run0 := by decide +kernel

private def box27686_9_gram987_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram987_run0.bind (run row27686Orientation.signs 25 0xa283a273a382826186b996b898b661a5a67196718671762186b961a59675a6719671762161a5a62161a5a621984061a5a621))).map Grid.toRows)
private def box27686_9_gram987_run32 : Option (Grid 12) := box27686_9_gram987_run32Rows.map Grid.ofRows
private theorem box27686_9_gram987_run32_eq : (box27686_9_gram987_run0.bind (run row27686Orientation.signs 25 0xa283a273a382826186b996b898b661a5a67196718671762186b961a59675a6719671762161a5a62161a5a621984061a5a621)) = box27686_9_gram987_run32 := by decide +kernel

private theorem box27686_9_gram987_run : box27686_9_gram986_left.bind (run row27686Orientation.signs 57 0xa283a273a382826186b996b898b661a5a67196718671762186b961a59675a6719671762161a5a62161a5a621984061a5a62184a061a5a273a372a0515031a62197402130a27382739543a372957154715371a271974140313270213084a732a787a3a2738073914375a1a471a37143717031) = box27686_9_gram987_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xa283a273a382826186b996b898b661a5a67196718671762186b961a59675a6719671762161a5a62161a5a621984061a5a62184a061a5a273a372a0515031a62197402130a27382739543a372957154715371a271974140313270213084a732a787a3a2738073914375a1a471a37143717031 box27686_9_gram987_run0_eq (box27686_9_gram987_run32_eq)

def box27686_9_gram987 : Tree 12 := .close 57 0xa283a273a382826186b996b898b661a5a67196718671762186b961a59675a6719671762161a5a62161a5a621984061a5a62184a061a5a273a372a0515031a62197402130a27382739543a372957154715371a271974140313270213084a732a787a3a2738073914375a1a471a37143717031
private theorem box27686_9_gram987_checked : box27686_9_gram987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram986_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram987_run (by decide +kernel)

private def box27686_9_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram986_right.bind (run row27686Orientation.signs 17 0x321032a721a7a273a372a3212130321021a7a273a3723270213032a7a273a3717031))).map Grid.toRows)
private def box27686_9_gram988_run0 : Option (Grid 12) := box27686_9_gram988_run0Rows.map Grid.ofRows
private theorem box27686_9_gram988_run0_eq : (box27686_9_gram986_right.bind (run row27686Orientation.signs 17 0x321032a721a7a273a372a3212130321021a7a273a3723270213032a7a273a3717031)) = box27686_9_gram988_run0 := by decide +kernel

private theorem box27686_9_gram988_run : box27686_9_gram986_right.bind (run row27686Orientation.signs 17 0x321032a721a7a273a372a3212130321021a7a273a3723270213032a7a273a3717031) = box27686_9_gram988_run0 :=
  box27686_9_gram988_run0_eq

def box27686_9_gram988 : Tree 12 := .close 17 0x321032a721a7a273a372a3212130321021a7a273a3723270213032a7a273a3717031
private theorem box27686_9_gram988_checked : box27686_9_gram988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram986_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram988_run (by decide +kernel)

def box27686_9_gram986 : Tree 12 := .split 1 0x3270 1 7 (-53542328021615) box27686_9_gram987 box27686_9_gram988
private theorem box27686_9_gram986_checked : box27686_9_gram986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram985_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram986_run box27686_9_gram986_left_eq box27686_9_gram986_right_eq box27686_9_gram987_checked box27686_9_gram988_checked

private def box27686_9_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram985_right.bind (run row27686Orientation.signs 10 0x2130a05160213270213032a7a273a37170313270))).map Grid.toRows)
private def box27686_9_gram989_run0 : Option (Grid 12) := box27686_9_gram989_run0Rows.map Grid.ofRows
private theorem box27686_9_gram989_run0_eq : (box27686_9_gram985_right.bind (run row27686Orientation.signs 10 0x2130a05160213270213032a7a273a37170313270)) = box27686_9_gram989_run0 := by decide +kernel

private theorem box27686_9_gram989_run : box27686_9_gram985_right.bind (run row27686Orientation.signs 10 0x2130a05160213270213032a7a273a37170313270) = box27686_9_gram989_run0 :=
  box27686_9_gram989_run0_eq

private def box27686_9_gram989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram989_run0 0 0 1 7 (-53542328021615) false).map Grid.toRows)
private def box27686_9_gram989_left : Option (Grid 12) := box27686_9_gram989_leftRows.map Grid.ofRows
private theorem box27686_9_gram989_left_eq : splitChild? row27686Orientation.signs box27686_9_gram989_run0 0 0 1 7 (-53542328021615) false = box27686_9_gram989_left := by decide +kernel

private def box27686_9_gram989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram989_run0 0 0 1 7 (-53542328021615) true).map Grid.toRows)
private def box27686_9_gram989_right : Option (Grid 12) := box27686_9_gram989_rightRows.map Grid.ofRows
private theorem box27686_9_gram989_right_eq : splitChild? row27686Orientation.signs box27686_9_gram989_run0 0 0 1 7 (-53542328021615) true = box27686_9_gram989_right := by decide +kernel

private def box27686_9_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram989_left.bind (run row27686Orientation.signs 32 0xa382a372a2718271826182302130321086b932a796756175217487a3a3517621984097409540213042a761a597537653a3725371a2714271a45195415431423150314031a62184a032702130632084a732a787a3a0738073607275a1a4715471a37153714371a271705175317031))).map Grid.toRows)
private def box27686_9_gram990_run0 : Option (Grid 12) := box27686_9_gram990_run0Rows.map Grid.ofRows
private theorem box27686_9_gram990_run0_eq : (box27686_9_gram989_left.bind (run row27686Orientation.signs 32 0xa382a372a2718271826182302130321086b932a796756175217487a3a3517621984097409540213042a761a597537653a3725371a2714271a45195415431423150314031a62184a032702130632084a732a787a3a0738073607275a1a4715471a37153714371a271705175317031)) = box27686_9_gram990_run0 := by decide +kernel

private def box27686_9_gram990_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram990_run0.bind (run row27686Orientation.signs 23 0xa382a372a2718271826182302130321086b932a796756175217487a3a3517621984097409540213042a761a59753))).map Grid.toRows)
private def box27686_9_gram990_run32 : Option (Grid 12) := box27686_9_gram990_run32Rows.map Grid.ofRows
private theorem box27686_9_gram990_run32_eq : (box27686_9_gram990_run0.bind (run row27686Orientation.signs 23 0xa382a372a2718271826182302130321086b932a796756175217487a3a3517621984097409540213042a761a59753)) = box27686_9_gram990_run32 := by decide +kernel

private theorem box27686_9_gram990_run : box27686_9_gram989_left.bind (run row27686Orientation.signs 55 0xa382a372a2718271826182302130321086b932a796756175217487a3a3517621984097409540213042a761a597537653a3725371a2714271a45195415431423150314031a62184a032702130632084a732a787a3a0738073607275a1a4715471a37153714371a271705175317031) = box27686_9_gram990_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xa382a372a2718271826182302130321086b932a796756175217487a3a3517621984097409540213042a761a597537653a3725371a2714271a45195415431423150314031a62184a032702130632084a732a787a3a0738073607275a1a4715471a37153714371a271705175317031 box27686_9_gram990_run0_eq (box27686_9_gram990_run32_eq)

def box27686_9_gram990 : Tree 12 := .close 55 0xa382a372a2718271826182302130321086b932a796756175217487a3a3517621984097409540213042a761a597537653a3725371a2714271a45195415431423150314031a62184a032702130632084a732a787a3a0738073607275a1a4715471a37153714371a271705175317031
private theorem box27686_9_gram990_checked : box27686_9_gram990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram989_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram990_run (by decide +kernel)

private def box27686_9_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram989_right.bind (run row27686Orientation.signs 11 0x724142312130321042a732a721a7a471a3714371a271))).map Grid.toRows)
private def box27686_9_gram991_run0 : Option (Grid 12) := box27686_9_gram991_run0Rows.map Grid.ofRows
private theorem box27686_9_gram991_run0_eq : (box27686_9_gram989_right.bind (run row27686Orientation.signs 11 0x724142312130321042a732a721a7a471a3714371a271)) = box27686_9_gram991_run0 := by decide +kernel

private theorem box27686_9_gram991_run : box27686_9_gram989_right.bind (run row27686Orientation.signs 11 0x724142312130321042a732a721a7a471a3714371a271) = box27686_9_gram991_run0 :=
  box27686_9_gram991_run0_eq

def box27686_9_gram991 : Tree 12 := .close 11 0x724142312130321042a732a721a7a471a3714371a271
private theorem box27686_9_gram991_checked : box27686_9_gram991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram989_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram991_run (by decide +kernel)

def box27686_9_gram989 : Tree 12 := .split 10 0x2130a05160213270213032a7a273a37170313270 1 7 (-53542328021615) box27686_9_gram990 box27686_9_gram991
private theorem box27686_9_gram989_checked : box27686_9_gram989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram985_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram989_run box27686_9_gram989_left_eq box27686_9_gram989_right_eq box27686_9_gram990_checked box27686_9_gram991_checked

def box27686_9_gram985 : Tree 12 := .split 4 0x705161a5507375a1 3 7 (97315743676151) box27686_9_gram986 box27686_9_gram989
private theorem box27686_9_gram985_checked : box27686_9_gram985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram969_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram985_run box27686_9_gram985_left_eq box27686_9_gram985_right_eq box27686_9_gram986_checked box27686_9_gram989_checked

def box27686_9_gram969 : Tree 12 := .split 3 0x954154717031 1 10 (135438415910916) box27686_9_gram970 box27686_9_gram985
theorem box27686_9_gram969_checked : box27686_9_gram969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram968_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram969_run box27686_9_gram969_left_eq box27686_9_gram969_right_eq box27686_9_gram970_checked box27686_9_gram985_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
