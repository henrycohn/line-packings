module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

/-! # Gram checks for row 36647 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_1_gram209_run : box36647_1_gram1_right.bind (run row36647Orientation.signs 0 0x0) = box36647_1_gram1_right :=
  run_from_zero row36647Orientation.signs 0 box36647_1_gram1_right

private def box36647_1_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram1_right 0 0 5 6 (91405350363414) false).map Grid.toRows)
private def box36647_1_gram209_left : Option (Grid 11) := box36647_1_gram209_leftRows.map Grid.ofRows
private theorem box36647_1_gram209_left_eq : splitChild? row36647Orientation.signs box36647_1_gram1_right 0 0 5 6 (91405350363414) false = box36647_1_gram209_left := by decide +kernel

private def box36647_1_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram1_right 0 0 5 6 (91405350363414) true).map Grid.toRows)
private def box36647_1_gram209_right : Option (Grid 11) := box36647_1_gram209_rightRows.map Grid.ofRows
private theorem box36647_1_gram209_right_eq : splitChild? row36647Orientation.signs box36647_1_gram1_right 0 0 5 6 (91405350363414) true = box36647_1_gram209_right := by decide +kernel

private def box36647_1_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram209_left.bind (run row36647Orientation.signs 3 0x92a661a5a265))).map Grid.toRows)
private def box36647_1_gram210_run0 : Option (Grid 11) := box36647_1_gram210_run0Rows.map Grid.ofRows
private theorem box36647_1_gram210_run0_eq : (box36647_1_gram209_left.bind (run row36647Orientation.signs 3 0x92a661a5a265)) = box36647_1_gram210_run0 := by decide +kernel

private theorem box36647_1_gram210_run : box36647_1_gram209_left.bind (run row36647Orientation.signs 3 0x92a661a5a265) = box36647_1_gram210_run0 :=
  box36647_1_gram210_run0_eq

private def box36647_1_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram210_run0 0 0 4 5 (39569293513950) false).map Grid.toRows)
private def box36647_1_gram210_left : Option (Grid 11) := box36647_1_gram210_leftRows.map Grid.ofRows
private theorem box36647_1_gram210_left_eq : splitChild? row36647Orientation.signs box36647_1_gram210_run0 0 0 4 5 (39569293513950) false = box36647_1_gram210_left := by decide +kernel

private def box36647_1_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram210_run0 0 0 4 5 (39569293513950) true).map Grid.toRows)
private def box36647_1_gram210_right : Option (Grid 11) := box36647_1_gram210_rightRows.map Grid.ofRows
private theorem box36647_1_gram210_right_eq : splitChild? row36647Orientation.signs box36647_1_gram210_run0 0 0 4 5 (39569293513950) true = box36647_1_gram210_right := by decide +kernel

private def box36647_1_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram210_left.bind (run row36647Orientation.signs 2 0xa4514251))).map Grid.toRows)
private def box36647_1_gram211_run0 : Option (Grid 11) := box36647_1_gram211_run0Rows.map Grid.ofRows
private theorem box36647_1_gram211_run0_eq : (box36647_1_gram210_left.bind (run row36647Orientation.signs 2 0xa4514251)) = box36647_1_gram211_run0 := by decide +kernel

private theorem box36647_1_gram211_run : box36647_1_gram210_left.bind (run row36647Orientation.signs 2 0xa4514251) = box36647_1_gram211_run0 :=
  box36647_1_gram211_run0_eq

private def box36647_1_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram211_run0 0 0 4 6 (-39569293513950) false).map Grid.toRows)
private def box36647_1_gram211_left : Option (Grid 11) := box36647_1_gram211_leftRows.map Grid.ofRows
private theorem box36647_1_gram211_left_eq : splitChild? row36647Orientation.signs box36647_1_gram211_run0 0 0 4 6 (-39569293513950) false = box36647_1_gram211_left := by decide +kernel

private def box36647_1_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram211_run0 0 0 4 6 (-39569293513950) true).map Grid.toRows)
private def box36647_1_gram211_right : Option (Grid 11) := box36647_1_gram211_rightRows.map Grid.ofRows
private theorem box36647_1_gram211_right_eq : splitChild? row36647Orientation.signs box36647_1_gram211_run0 0 0 4 6 (-39569293513950) true = box36647_1_gram211_right := by decide +kernel

private def box36647_1_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram211_left.bind (run row36647Orientation.signs 5 0x21a66194915442a69564))).map Grid.toRows)
private def box36647_1_gram212_run0 : Option (Grid 11) := box36647_1_gram212_run0Rows.map Grid.ofRows
private theorem box36647_1_gram212_run0_eq : (box36647_1_gram211_left.bind (run row36647Orientation.signs 5 0x21a66194915442a69564)) = box36647_1_gram212_run0 := by decide +kernel

private theorem box36647_1_gram212_run : box36647_1_gram211_left.bind (run row36647Orientation.signs 5 0x21a66194915442a69564) = box36647_1_gram212_run0 :=
  box36647_1_gram212_run0_eq

private def box36647_1_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram212_run0 0 0 5 6 (41710963579160) false).map Grid.toRows)
private def box36647_1_gram212_left : Option (Grid 11) := box36647_1_gram212_leftRows.map Grid.ofRows
private theorem box36647_1_gram212_left_eq : splitChild? row36647Orientation.signs box36647_1_gram212_run0 0 0 5 6 (41710963579160) false = box36647_1_gram212_left := by decide +kernel

private def box36647_1_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram212_run0 0 0 5 6 (41710963579160) true).map Grid.toRows)
private def box36647_1_gram212_right : Option (Grid 11) := box36647_1_gram212_rightRows.map Grid.ofRows
private theorem box36647_1_gram212_right_eq : splitChild? row36647Orientation.signs box36647_1_gram212_run0 0 0 5 6 (41710963579160) true = box36647_1_gram212_right := by decide +kernel

private def box36647_1_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram212_left.bind (run row36647Orientation.signs 8 0x8073879270928062984286a19041421092a682a54065a96485649164816491546054a962a4615461502192a621a686a56194a96495648564915465a2a461546161a5a265))).map Grid.toRows)
private def box36647_1_gram213_run0 : Option (Grid 11) := box36647_1_gram213_run0Rows.map Grid.ofRows
private theorem box36647_1_gram213_run0_eq : (box36647_1_gram212_left.bind (run row36647Orientation.signs 8 0x8073879270928062984286a19041421092a682a54065a96485649164816491546054a962a4615461502192a621a686a56194a96495648564915465a2a461546161a5a265)) = box36647_1_gram213_run0 := by decide +kernel

private def box36647_1_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram213_run0.bind (run row36647Orientation.signs 8 0x8073879270928062984286a19041421092a682a54065a96485649164816491546054a962a4615461502192a621a686a56194a964))).map Grid.toRows)
private def box36647_1_gram213_run8 : Option (Grid 11) := box36647_1_gram213_run8Rows.map Grid.ofRows
private theorem box36647_1_gram213_run8_eq : (box36647_1_gram213_run0.bind (run row36647Orientation.signs 8 0x8073879270928062984286a19041421092a682a54065a96485649164816491546054a962a4615461502192a621a686a56194a964)) = box36647_1_gram213_run8 := by decide +kernel

private def box36647_1_gram213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram213_run8.bind (run row36647Orientation.signs 8 0x8073879270928062984286a19041421092a682a54065a96485649164816491546054a962))).map Grid.toRows)
private def box36647_1_gram213_run16 : Option (Grid 11) := box36647_1_gram213_run16Rows.map Grid.ofRows
private theorem box36647_1_gram213_run16_eq : (box36647_1_gram213_run8.bind (run row36647Orientation.signs 8 0x8073879270928062984286a19041421092a682a54065a96485649164816491546054a962)) = box36647_1_gram213_run16 := by decide +kernel

private def box36647_1_gram213_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram213_run16.bind (run row36647Orientation.signs 8 0x8073879270928062984286a19041421092a682a5))).map Grid.toRows)
private def box36647_1_gram213_run24 : Option (Grid 11) := box36647_1_gram213_run24Rows.map Grid.ofRows
private theorem box36647_1_gram213_run24_eq : (box36647_1_gram213_run16.bind (run row36647Orientation.signs 8 0x8073879270928062984286a19041421092a682a5)) = box36647_1_gram213_run24 := by decide +kernel

private def box36647_1_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram213_run24.bind (run row36647Orientation.signs 2 0x80738792))).map Grid.toRows)
private def box36647_1_gram213_run32 : Option (Grid 11) := box36647_1_gram213_run32Rows.map Grid.ofRows
private theorem box36647_1_gram213_run32_eq : (box36647_1_gram213_run24.bind (run row36647Orientation.signs 2 0x80738792)) = box36647_1_gram213_run32 := by decide +kernel

private theorem box36647_1_gram213_run : box36647_1_gram212_left.bind (run row36647Orientation.signs 34 0x8073879270928062984286a19041421092a682a54065a96485649164816491546054a962a4615461502192a621a686a56194a96495648564915465a2a461546161a5a265) = box36647_1_gram213_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x8073879270928062984286a19041421092a682a54065a96485649164816491546054a962a4615461502192a621a686a56194a96495648564915465a2a461546161a5a265 box36647_1_gram213_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x8073879270928062984286a19041421092a682a54065a96485649164816491546054a962a4615461502192a621a686a56194a964 box36647_1_gram213_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x8073879270928062984286a19041421092a682a54065a96485649164816491546054a962 box36647_1_gram213_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x8073879270928062984286a19041421092a682a5 box36647_1_gram213_run24_eq (box36647_1_gram213_run32_eq))))

def box36647_1_gram213 : Tree 11 := .close 34 0x8073879270928062984286a19041421092a682a54065a96485649164816491546054a962a4615461502192a621a686a56194a96495648564915465a2a461546161a5a265
private theorem box36647_1_gram213_checked : box36647_1_gram213.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram212_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram213_run (by decide +kernel)

private def box36647_1_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram212_right.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a15061904182a56194986485649264916481646054546250626452421091a686a542654065a9648564605450626052a46154615061604186a540656194856460545062604192a691a6406586a4a9646054a461502121a6a2656152))).map Grid.toRows)
private def box36647_1_gram214_run0 : Option (Grid 11) := box36647_1_gram214_run0Rows.map Grid.ofRows
private theorem box36647_1_gram214_run0_eq : (box36647_1_gram212_right.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a15061904182a56194986485649264916481646054546250626452421091a686a542654065a9648564605450626052a46154615061604186a540656194856460545062604192a691a6406586a4a9646054a461502121a6a2656152)) = box36647_1_gram214_run0 := by decide +kernel

private def box36647_1_gram214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram214_run0.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a15061904182a56194986485649264916481646054546250626452421091a686a542654065a9648564605450626052a46154615061604186a540656194856460545062604192a691a64065))).map Grid.toRows)
private def box36647_1_gram214_run8 : Option (Grid 11) := box36647_1_gram214_run8Rows.map Grid.ofRows
private theorem box36647_1_gram214_run8_eq : (box36647_1_gram214_run0.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a15061904182a56194986485649264916481646054546250626452421091a686a542654065a9648564605450626052a46154615061604186a540656194856460545062604192a691a64065)) = box36647_1_gram214_run8 := by decide +kernel

private def box36647_1_gram214_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram214_run8.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a15061904182a56194986485649264916481646054546250626452421091a686a542654065a9648564605450626052a46154615061604186a54065))).map Grid.toRows)
private def box36647_1_gram214_run16 : Option (Grid 11) := box36647_1_gram214_run16Rows.map Grid.ofRows
private theorem box36647_1_gram214_run16_eq : (box36647_1_gram214_run8.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a15061904182a56194986485649264916481646054546250626452421091a686a542654065a9648564605450626052a46154615061604186a54065)) = box36647_1_gram214_run16 := by decide +kernel

private def box36647_1_gram214_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram214_run16.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a15061904182a56194986485649264916481646054546250626452421091a686a542654065a96485646054))).map Grid.toRows)
private def box36647_1_gram214_run24 : Option (Grid 11) := box36647_1_gram214_run24Rows.map Grid.ofRows
private theorem box36647_1_gram214_run24_eq : (box36647_1_gram214_run16.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a15061904182a56194986485649264916481646054546250626452421091a686a542654065a96485646054)) = box36647_1_gram214_run24 := by decide +kernel

private def box36647_1_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram214_run24.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a15061904182a56194986485649264916481646054546250626452))).map Grid.toRows)
private def box36647_1_gram214_run32 : Option (Grid 11) := box36647_1_gram214_run32Rows.map Grid.ofRows
private theorem box36647_1_gram214_run32_eq : (box36647_1_gram214_run24.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a15061904182a56194986485649264916481646054546250626452)) = box36647_1_gram214_run32 := by decide +kernel

private def box36647_1_gram214_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram214_run32.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a15061904182a561949864))).map Grid.toRows)
private def box36647_1_gram214_run40 : Option (Grid 11) := box36647_1_gram214_run40Rows.map Grid.ofRows
private theorem box36647_1_gram214_run40_eq : (box36647_1_gram214_run32.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a15061904182a561949864)) = box36647_1_gram214_run40 := by decide +kernel

private def box36647_1_gram214_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram214_run40.bind (run row36647Orientation.signs 4 0x8073879270928062))).map Grid.toRows)
private def box36647_1_gram214_run48 : Option (Grid 11) := box36647_1_gram214_run48Rows.map Grid.ofRows
private theorem box36647_1_gram214_run48_eq : (box36647_1_gram214_run40.bind (run row36647Orientation.signs 4 0x8073879270928062)) = box36647_1_gram214_run48 := by decide +kernel

private theorem box36647_1_gram214_run : box36647_1_gram212_right.bind (run row36647Orientation.signs 52 0x80738792709280626052984286a15061904182a56194986485649264916481646054546250626452421091a686a542654065a9648564605450626052a46154615061604186a540656194856460545062604192a691a6406586a4a9646054a461502121a6a2656152) = box36647_1_gram214_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x80738792709280626052984286a15061904182a56194986485649264916481646054546250626452421091a686a542654065a9648564605450626052a46154615061604186a540656194856460545062604192a691a6406586a4a9646054a461502121a6a2656152 box36647_1_gram214_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x80738792709280626052984286a15061904182a56194986485649264916481646054546250626452421091a686a542654065a9648564605450626052a46154615061604186a540656194856460545062604192a691a64065 box36647_1_gram214_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x80738792709280626052984286a15061904182a56194986485649264916481646054546250626452421091a686a542654065a9648564605450626052a46154615061604186a54065 box36647_1_gram214_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x80738792709280626052984286a15061904182a56194986485649264916481646054546250626452421091a686a542654065a96485646054 box36647_1_gram214_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x80738792709280626052984286a15061904182a56194986485649264916481646054546250626452 box36647_1_gram214_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x80738792709280626052984286a15061904182a561949864 box36647_1_gram214_run40_eq (box36647_1_gram214_run48_eq))))))

def box36647_1_gram214 : Tree 11 := .close 52 0x80738792709280626052984286a15061904182a56194986485649264916481646054546250626452421091a686a542654065a9648564605450626052a46154615061604186a540656194856460545062604192a691a6406586a4a9646054a461502121a6a2656152
private theorem box36647_1_gram214_checked : box36647_1_gram214.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram212_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram214_run (by decide +kernel)

def box36647_1_gram212 : Tree 11 := .split 5 0x21a66194915442a69564 5 6 (41710963579160) box36647_1_gram213 box36647_1_gram214
private theorem box36647_1_gram212_checked : box36647_1_gram212.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram211_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram212_run box36647_1_gram212_left_eq box36647_1_gram212_right_eq box36647_1_gram213_checked box36647_1_gram214_checked

private def box36647_1_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram211_right.bind (run row36647Orientation.signs 8 0x5041502140214296217521947264716471547692749292a691a66184a964a962a46292a6429661a5a2658194a9649154a462654292a64296a9649864))).map Grid.toRows)
private def box36647_1_gram215_run0 : Option (Grid 11) := box36647_1_gram215_run0Rows.map Grid.ofRows
private theorem box36647_1_gram215_run0_eq : (box36647_1_gram211_right.bind (run row36647Orientation.signs 8 0x5041502140214296217521947264716471547692749292a691a66184a964a962a46292a6429661a5a2658194a9649154a462654292a64296a9649864)) = box36647_1_gram215_run0 := by decide +kernel

private def box36647_1_gram215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram215_run0.bind (run row36647Orientation.signs 8 0x5041502140214296217521947264716471547692749292a691a66184a964a962a46292a6429661a5a2658194))).map Grid.toRows)
private def box36647_1_gram215_run8 : Option (Grid 11) := box36647_1_gram215_run8Rows.map Grid.ofRows
private theorem box36647_1_gram215_run8_eq : (box36647_1_gram215_run0.bind (run row36647Orientation.signs 8 0x5041502140214296217521947264716471547692749292a691a66184a964a962a46292a6429661a5a2658194)) = box36647_1_gram215_run8 := by decide +kernel

private def box36647_1_gram215_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram215_run8.bind (run row36647Orientation.signs 8 0x5041502140214296217521947264716471547692749292a691a66184))).map Grid.toRows)
private def box36647_1_gram215_run16 : Option (Grid 11) := box36647_1_gram215_run16Rows.map Grid.ofRows
private theorem box36647_1_gram215_run16_eq : (box36647_1_gram215_run8.bind (run row36647Orientation.signs 8 0x5041502140214296217521947264716471547692749292a691a66184)) = box36647_1_gram215_run16 := by decide +kernel

private def box36647_1_gram215_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram215_run16.bind (run row36647Orientation.signs 6 0x504150214021429621752194))).map Grid.toRows)
private def box36647_1_gram215_run24 : Option (Grid 11) := box36647_1_gram215_run24Rows.map Grid.ofRows
private theorem box36647_1_gram215_run24_eq : (box36647_1_gram215_run16.bind (run row36647Orientation.signs 6 0x504150214021429621752194)) = box36647_1_gram215_run24 := by decide +kernel

private theorem box36647_1_gram215_run : box36647_1_gram211_right.bind (run row36647Orientation.signs 30 0x5041502140214296217521947264716471547692749292a691a66184a964a962a46292a6429661a5a2658194a9649154a462654292a64296a9649864) = box36647_1_gram215_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x5041502140214296217521947264716471547692749292a691a66184a964a962a46292a6429661a5a2658194a9649154a462654292a64296a9649864 box36647_1_gram215_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x5041502140214296217521947264716471547692749292a691a66184a964a962a46292a6429661a5a2658194 box36647_1_gram215_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x5041502140214296217521947264716471547692749292a691a66184 box36647_1_gram215_run16_eq (box36647_1_gram215_run24_eq)))

def box36647_1_gram215 : Tree 11 := .close 30 0x5041502140214296217521947264716471547692749292a691a66184a964a962a46292a6429661a5a2658194a9649154a462654292a64296a9649864
private theorem box36647_1_gram215_checked : box36647_1_gram215.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram211_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram215_run (by decide +kernel)

def box36647_1_gram211 : Tree 11 := .split 2 0xa4514251 4 6 (-39569293513950) box36647_1_gram212 box36647_1_gram215
private theorem box36647_1_gram211_checked : box36647_1_gram211.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram210_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram211_run box36647_1_gram211_left_eq box36647_1_gram211_right_eq box36647_1_gram212_checked box36647_1_gram215_checked

private def box36647_1_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram210_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_1_gram216_run0 : Option (Grid 11) := box36647_1_gram216_run0Rows.map Grid.ofRows
private theorem box36647_1_gram216_run0_eq : (box36647_1_gram210_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_1_gram216_run0 := by decide +kernel

private theorem box36647_1_gram216_run : box36647_1_gram210_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_1_gram216_run0 :=
  box36647_1_gram216_run0_eq

private def box36647_1_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram216_run0 0 0 4 6 (-39569293513950) false).map Grid.toRows)
private def box36647_1_gram216_left : Option (Grid 11) := box36647_1_gram216_leftRows.map Grid.ofRows
private theorem box36647_1_gram216_left_eq : splitChild? row36647Orientation.signs box36647_1_gram216_run0 0 0 4 6 (-39569293513950) false = box36647_1_gram216_left := by decide +kernel

private def box36647_1_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram216_run0 0 0 4 6 (-39569293513950) true).map Grid.toRows)
private def box36647_1_gram216_right : Option (Grid 11) := box36647_1_gram216_rightRows.map Grid.ofRows
private theorem box36647_1_gram216_right_eq : splitChild? row36647Orientation.signs box36647_1_gram216_run0 0 0 4 6 (-39569293513950) true = box36647_1_gram216_right := by decide +kernel

private def box36647_1_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram216_left.bind (run row36647Orientation.signs 8 0x6451654161a561949154654242519564654121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a56542425142a621a661a5a265a452654242a66194))).map Grid.toRows)
private def box36647_1_gram217_run0 : Option (Grid 11) := box36647_1_gram217_run0Rows.map Grid.ofRows
private theorem box36647_1_gram217_run0_eq : (box36647_1_gram216_left.bind (run row36647Orientation.signs 8 0x6451654161a561949154654242519564654121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a56542425142a621a661a5a265a452654242a66194)) = box36647_1_gram217_run0 := by decide +kernel

private def box36647_1_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram217_run0.bind (run row36647Orientation.signs 8 0x6451654161a561949154654242519564654121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a565424251))).map Grid.toRows)
private def box36647_1_gram217_run8 : Option (Grid 11) := box36647_1_gram217_run8Rows.map Grid.ofRows
private theorem box36647_1_gram217_run8_eq : (box36647_1_gram217_run0.bind (run row36647Orientation.signs 8 0x6451654161a561949154654242519564654121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a565424251)) = box36647_1_gram217_run8 := by decide +kernel

private def box36647_1_gram217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram217_run8.bind (run row36647Orientation.signs 8 0x6451654161a561949154654242519564654121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a565424251))).map Grid.toRows)
private def box36647_1_gram217_run16 : Option (Grid 11) := box36647_1_gram217_run16Rows.map Grid.ofRows
private theorem box36647_1_gram217_run16_eq : (box36647_1_gram217_run8.bind (run row36647Orientation.signs 8 0x6451654161a561949154654242519564654121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a565424251)) = box36647_1_gram217_run16 := by decide +kernel

private def box36647_1_gram217_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram217_run16.bind (run row36647Orientation.signs 8 0x6451654161a561949154654242519564654121a661a56542425121a661a56542425121a661a565424251))).map Grid.toRows)
private def box36647_1_gram217_run24 : Option (Grid 11) := box36647_1_gram217_run24Rows.map Grid.ofRows
private theorem box36647_1_gram217_run24_eq : (box36647_1_gram217_run16.bind (run row36647Orientation.signs 8 0x6451654161a561949154654242519564654121a661a56542425121a661a56542425121a661a565424251)) = box36647_1_gram217_run24 := by decide +kernel

private def box36647_1_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram217_run24.bind (run row36647Orientation.signs 8 0x6451654161a561949154654242519564654121a661a565424251))).map Grid.toRows)
private def box36647_1_gram217_run32 : Option (Grid 11) := box36647_1_gram217_run32Rows.map Grid.ofRows
private theorem box36647_1_gram217_run32_eq : (box36647_1_gram217_run24.bind (run row36647Orientation.signs 8 0x6451654161a561949154654242519564654121a661a565424251)) = box36647_1_gram217_run32 := by decide +kernel

private def box36647_1_gram217_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram217_run32.bind (run row36647Orientation.signs 5 0x6451654161a561949154))).map Grid.toRows)
private def box36647_1_gram217_run40 : Option (Grid 11) := box36647_1_gram217_run40Rows.map Grid.ofRows
private theorem box36647_1_gram217_run40_eq : (box36647_1_gram217_run32.bind (run row36647Orientation.signs 5 0x6451654161a561949154)) = box36647_1_gram217_run40 := by decide +kernel

private theorem box36647_1_gram217_run : box36647_1_gram216_left.bind (run row36647Orientation.signs 45 0x6451654161a561949154654242519564654121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a56542425142a621a661a5a265a452654242a66194) = box36647_1_gram217_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x6451654161a561949154654242519564654121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a56542425142a621a661a5a265a452654242a66194 box36647_1_gram217_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x6451654161a561949154654242519564654121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a565424251 box36647_1_gram217_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x6451654161a561949154654242519564654121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a565424251 box36647_1_gram217_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x6451654161a561949154654242519564654121a661a56542425121a661a56542425121a661a565424251 box36647_1_gram217_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x6451654161a561949154654242519564654121a661a565424251 box36647_1_gram217_run32_eq (box36647_1_gram217_run40_eq)))))

def box36647_1_gram217 : Tree 11 := .close 45 0x6451654161a561949154654242519564654121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a56542425121a661a56542425142a621a661a5a265a452654242a66194
private theorem box36647_1_gram217_checked : box36647_1_gram217.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram216_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram217_run (by decide +kernel)

private def box36647_1_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram216_right.bind (run row36647Orientation.signs 8 0x4296426565a4a4626542425192a621a6429692766184a9647654))).map Grid.toRows)
private def box36647_1_gram218_run0 : Option (Grid 11) := box36647_1_gram218_run0Rows.map Grid.ofRows
private theorem box36647_1_gram218_run0_eq : (box36647_1_gram216_right.bind (run row36647Orientation.signs 8 0x4296426565a4a4626542425192a621a6429692766184a9647654)) = box36647_1_gram218_run0 := by decide +kernel

private def box36647_1_gram218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram218_run0.bind (run row36647Orientation.signs 5 0x4296426565a4a4626542))).map Grid.toRows)
private def box36647_1_gram218_run8 : Option (Grid 11) := box36647_1_gram218_run8Rows.map Grid.ofRows
private theorem box36647_1_gram218_run8_eq : (box36647_1_gram218_run0.bind (run row36647Orientation.signs 5 0x4296426565a4a4626542)) = box36647_1_gram218_run8 := by decide +kernel

private theorem box36647_1_gram218_run : box36647_1_gram216_right.bind (run row36647Orientation.signs 13 0x4296426565a4a4626542425192a621a6429692766184a9647654) = box36647_1_gram218_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x4296426565a4a4626542425192a621a6429692766184a9647654 box36647_1_gram218_run0_eq (box36647_1_gram218_run8_eq)

def box36647_1_gram218 : Tree 11 := .close 13 0x4296426565a4a4626542425192a621a6429692766184a9647654
private theorem box36647_1_gram218_checked : box36647_1_gram218.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram216_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram218_run (by decide +kernel)

def box36647_1_gram216 : Tree 11 := .split 1 0x4251 4 6 (-39569293513950) box36647_1_gram217 box36647_1_gram218
private theorem box36647_1_gram216_checked : box36647_1_gram216.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram210_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram216_run box36647_1_gram216_left_eq box36647_1_gram216_right_eq box36647_1_gram217_checked box36647_1_gram218_checked

def box36647_1_gram210 : Tree 11 := .split 3 0x92a661a5a265 4 5 (39569293513950) box36647_1_gram211 box36647_1_gram216
private theorem box36647_1_gram210_checked : box36647_1_gram210.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram209_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram210_run box36647_1_gram210_left_eq box36647_1_gram210_right_eq box36647_1_gram211_checked box36647_1_gram216_checked

private def box36647_1_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram209_right.bind (run row36647Orientation.signs 2 0x92767652))).map Grid.toRows)
private def box36647_1_gram219_run0 : Option (Grid 11) := box36647_1_gram219_run0Rows.map Grid.ofRows
private theorem box36647_1_gram219_run0_eq : (box36647_1_gram209_right.bind (run row36647Orientation.signs 2 0x92767652)) = box36647_1_gram219_run0 := by decide +kernel

private theorem box36647_1_gram219_run : box36647_1_gram209_right.bind (run row36647Orientation.signs 2 0x92767652) = box36647_1_gram219_run0 :=
  box36647_1_gram219_run0_eq

private def box36647_1_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram219_run0 0 0 4 5 (39569293513950) false).map Grid.toRows)
private def box36647_1_gram219_left : Option (Grid 11) := box36647_1_gram219_leftRows.map Grid.ofRows
private theorem box36647_1_gram219_left_eq : splitChild? row36647Orientation.signs box36647_1_gram219_run0 0 0 4 5 (39569293513950) false = box36647_1_gram219_left := by decide +kernel

private def box36647_1_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram219_run0 0 0 4 5 (39569293513950) true).map Grid.toRows)
private def box36647_1_gram219_right : Option (Grid 11) := box36647_1_gram219_rightRows.map Grid.ofRows
private theorem box36647_1_gram219_right_eq : splitChild? row36647Orientation.signs box36647_1_gram219_run0 0 0 4 5 (39569293513950) true = box36647_1_gram219_right := by decide +kernel

private def box36647_1_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram219_left.bind (run row36647Orientation.signs 4 0x6452429691544251))).map Grid.toRows)
private def box36647_1_gram220_run0 : Option (Grid 11) := box36647_1_gram220_run0Rows.map Grid.ofRows
private theorem box36647_1_gram220_run0_eq : (box36647_1_gram219_left.bind (run row36647Orientation.signs 4 0x6452429691544251)) = box36647_1_gram220_run0 := by decide +kernel

private theorem box36647_1_gram220_run : box36647_1_gram219_left.bind (run row36647Orientation.signs 4 0x6452429691544251) = box36647_1_gram220_run0 :=
  box36647_1_gram220_run0_eq

private def box36647_1_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram220_run0 0 0 5 6 (143241407212878) false).map Grid.toRows)
private def box36647_1_gram220_left : Option (Grid 11) := box36647_1_gram220_leftRows.map Grid.ofRows
private theorem box36647_1_gram220_left_eq : splitChild? row36647Orientation.signs box36647_1_gram220_run0 0 0 5 6 (143241407212878) false = box36647_1_gram220_left := by decide +kernel

private def box36647_1_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram220_run0 0 0 5 6 (143241407212878) true).map Grid.toRows)
private def box36647_1_gram220_right : Option (Grid 11) := box36647_1_gram220_rightRows.map Grid.ofRows
private theorem box36647_1_gram220_right_eq : splitChild? row36647Orientation.signs box36647_1_gram220_run0 0 0 5 6 (143241407212878) true = box36647_1_gram220_right := by decide +kernel

private def box36647_1_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram220_left.bind (run row36647Orientation.signs 8 0x50415021402121a6a2654265619491649154546264526152654242a621a621a5a265619464526152))).map Grid.toRows)
private def box36647_1_gram221_run0 : Option (Grid 11) := box36647_1_gram221_run0Rows.map Grid.ofRows
private theorem box36647_1_gram221_run0_eq : (box36647_1_gram220_left.bind (run row36647Orientation.signs 8 0x50415021402121a6a2654265619491649154546264526152654242a621a621a5a265619464526152)) = box36647_1_gram221_run0 := by decide +kernel

private def box36647_1_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram221_run0.bind (run row36647Orientation.signs 8 0x50415021402121a6a2654265619491649154546264526152))).map Grid.toRows)
private def box36647_1_gram221_run8 : Option (Grid 11) := box36647_1_gram221_run8Rows.map Grid.ofRows
private theorem box36647_1_gram221_run8_eq : (box36647_1_gram221_run0.bind (run row36647Orientation.signs 8 0x50415021402121a6a2654265619491649154546264526152)) = box36647_1_gram221_run8 := by decide +kernel

private def box36647_1_gram221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram221_run8.bind (run row36647Orientation.signs 4 0x50415021402121a6))).map Grid.toRows)
private def box36647_1_gram221_run16 : Option (Grid 11) := box36647_1_gram221_run16Rows.map Grid.ofRows
private theorem box36647_1_gram221_run16_eq : (box36647_1_gram221_run8.bind (run row36647Orientation.signs 4 0x50415021402121a6)) = box36647_1_gram221_run16 := by decide +kernel

private theorem box36647_1_gram221_run : box36647_1_gram220_left.bind (run row36647Orientation.signs 20 0x50415021402121a6a2654265619491649154546264526152654242a621a621a5a265619464526152) = box36647_1_gram221_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x50415021402121a6a2654265619491649154546264526152654242a621a621a5a265619464526152 box36647_1_gram221_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x50415021402121a6a2654265619491649154546264526152 box36647_1_gram221_run8_eq (box36647_1_gram221_run16_eq))

def box36647_1_gram221 : Tree 11 := .close 20 0x50415021402121a6a2654265619491649154546264526152654242a621a621a5a265619464526152
private theorem box36647_1_gram221_checked : box36647_1_gram221.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram220_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram221_run (by decide +kernel)

private def box36647_1_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram220_right.bind (run row36647Orientation.signs 8 0x425121a542655462654242a6a465a265))).map Grid.toRows)
private def box36647_1_gram222_run0 : Option (Grid 11) := box36647_1_gram222_run0Rows.map Grid.ofRows
private theorem box36647_1_gram222_run0_eq : (box36647_1_gram220_right.bind (run row36647Orientation.signs 8 0x425121a542655462654242a6a465a265)) = box36647_1_gram222_run0 := by decide +kernel

private theorem box36647_1_gram222_run : box36647_1_gram220_right.bind (run row36647Orientation.signs 8 0x425121a542655462654242a6a465a265) = box36647_1_gram222_run0 :=
  box36647_1_gram222_run0_eq

def box36647_1_gram222 : Tree 11 := .close 8 0x425121a542655462654242a6a465a265
private theorem box36647_1_gram222_checked : box36647_1_gram222.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram220_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram222_run (by decide +kernel)

def box36647_1_gram220 : Tree 11 := .split 4 0x6452429691544251 5 6 (143241407212878) box36647_1_gram221 box36647_1_gram222
private theorem box36647_1_gram220_checked : box36647_1_gram220.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram219_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram220_run box36647_1_gram220_left_eq box36647_1_gram220_right_eq box36647_1_gram221_checked box36647_1_gram222_checked

private def box36647_1_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram219_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_1_gram223_run0 : Option (Grid 11) := box36647_1_gram223_run0Rows.map Grid.ofRows
private theorem box36647_1_gram223_run0_eq : (box36647_1_gram219_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_1_gram223_run0 := by decide +kernel

private theorem box36647_1_gram223_run : box36647_1_gram219_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_1_gram223_run0 :=
  box36647_1_gram223_run0_eq

private def box36647_1_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram223_run0 0 0 4 6 (-39569293513950) false).map Grid.toRows)
private def box36647_1_gram223_left : Option (Grid 11) := box36647_1_gram223_leftRows.map Grid.ofRows
private theorem box36647_1_gram223_left_eq : splitChild? row36647Orientation.signs box36647_1_gram223_run0 0 0 4 6 (-39569293513950) false = box36647_1_gram223_left := by decide +kernel

private def box36647_1_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram223_run0 0 0 4 6 (-39569293513950) true).map Grid.toRows)
private def box36647_1_gram223_right : Option (Grid 11) := box36647_1_gram223_rightRows.map Grid.ofRows
private theorem box36647_1_gram223_right_eq : splitChild? row36647Orientation.signs box36647_1_gram223_run0 0 0 4 6 (-39569293513950) true = box36647_1_gram223_right := by decide +kernel

private theorem box36647_1_gram224_run : box36647_1_gram223_left.bind (run row36647Orientation.signs 0 0x0) = box36647_1_gram223_left :=
  run_from_zero row36647Orientation.signs 0 box36647_1_gram223_left

private def box36647_1_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram223_left 0 0 5 6 (143241407212878) false).map Grid.toRows)
private def box36647_1_gram224_left : Option (Grid 11) := box36647_1_gram224_leftRows.map Grid.ofRows
private theorem box36647_1_gram224_left_eq : splitChild? row36647Orientation.signs box36647_1_gram223_left 0 0 5 6 (143241407212878) false = box36647_1_gram224_left := by decide +kernel

private def box36647_1_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram223_left 0 0 5 6 (143241407212878) true).map Grid.toRows)
private def box36647_1_gram224_right : Option (Grid 11) := box36647_1_gram224_rightRows.map Grid.ofRows
private theorem box36647_1_gram224_right_eq : splitChild? row36647Orientation.signs box36647_1_gram223_left 0 0 5 6 (143241407212878) true = box36647_1_gram224_right := by decide +kernel

private def box36647_1_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram224_left.bind (run row36647Orientation.signs 5 0x6542425142a621a5a265))).map Grid.toRows)
private def box36647_1_gram225_run0 : Option (Grid 11) := box36647_1_gram225_run0Rows.map Grid.ofRows
private theorem box36647_1_gram225_run0_eq : (box36647_1_gram224_left.bind (run row36647Orientation.signs 5 0x6542425142a621a5a265)) = box36647_1_gram225_run0 := by decide +kernel

private theorem box36647_1_gram225_run : box36647_1_gram224_left.bind (run row36647Orientation.signs 5 0x6542425142a621a5a265) = box36647_1_gram225_run0 :=
  box36647_1_gram225_run0_eq

def box36647_1_gram225 : Tree 11 := .close 5 0x6542425142a621a5a265
private theorem box36647_1_gram225_checked : box36647_1_gram225.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram224_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram225_run (by decide +kernel)

private def box36647_1_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram224_right.bind (run row36647Orientation.signs 8 0x764242977694746242514296927621a5a2657652))).map Grid.toRows)
private def box36647_1_gram226_run0 : Option (Grid 11) := box36647_1_gram226_run0Rows.map Grid.ofRows
private theorem box36647_1_gram226_run0_eq : (box36647_1_gram224_right.bind (run row36647Orientation.signs 8 0x764242977694746242514296927621a5a2657652)) = box36647_1_gram226_run0 := by decide +kernel

private def box36647_1_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram226_run0.bind (run row36647Orientation.signs 2 0x76424297))).map Grid.toRows)
private def box36647_1_gram226_run8 : Option (Grid 11) := box36647_1_gram226_run8Rows.map Grid.ofRows
private theorem box36647_1_gram226_run8_eq : (box36647_1_gram226_run0.bind (run row36647Orientation.signs 2 0x76424297)) = box36647_1_gram226_run8 := by decide +kernel

private theorem box36647_1_gram226_run : box36647_1_gram224_right.bind (run row36647Orientation.signs 10 0x764242977694746242514296927621a5a2657652) = box36647_1_gram226_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x764242977694746242514296927621a5a2657652 box36647_1_gram226_run0_eq (box36647_1_gram226_run8_eq)

def box36647_1_gram226 : Tree 11 := .close 10 0x764242977694746242514296927621a5a2657652
private theorem box36647_1_gram226_checked : box36647_1_gram226.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram224_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram226_run (by decide +kernel)

def box36647_1_gram224 : Tree 11 := .split 0 0x0 5 6 (143241407212878) box36647_1_gram225 box36647_1_gram226
private theorem box36647_1_gram224_checked : box36647_1_gram224.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram223_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram224_run box36647_1_gram224_left_eq box36647_1_gram224_right_eq box36647_1_gram225_checked box36647_1_gram226_checked

private def box36647_1_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram223_right.bind (run row36647Orientation.signs 8 0x625464727462546276526452764265424296))).map Grid.toRows)
private def box36647_1_gram227_run0 : Option (Grid 11) := box36647_1_gram227_run0Rows.map Grid.ofRows
private theorem box36647_1_gram227_run0_eq : (box36647_1_gram223_right.bind (run row36647Orientation.signs 8 0x625464727462546276526452764265424296)) = box36647_1_gram227_run0 := by decide +kernel

private def box36647_1_gram227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram227_run0.bind (run row36647Orientation.signs 1 0x6254))).map Grid.toRows)
private def box36647_1_gram227_run8 : Option (Grid 11) := box36647_1_gram227_run8Rows.map Grid.ofRows
private theorem box36647_1_gram227_run8_eq : (box36647_1_gram227_run0.bind (run row36647Orientation.signs 1 0x6254)) = box36647_1_gram227_run8 := by decide +kernel

private theorem box36647_1_gram227_run : box36647_1_gram223_right.bind (run row36647Orientation.signs 9 0x625464727462546276526452764265424296) = box36647_1_gram227_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x625464727462546276526452764265424296 box36647_1_gram227_run0_eq (box36647_1_gram227_run8_eq)

def box36647_1_gram227 : Tree 11 := .close 9 0x625464727462546276526452764265424296
private theorem box36647_1_gram227_checked : box36647_1_gram227.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram223_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram227_run (by decide +kernel)

def box36647_1_gram223 : Tree 11 := .split 1 0x4251 4 6 (-39569293513950) box36647_1_gram224 box36647_1_gram227
private theorem box36647_1_gram223_checked : box36647_1_gram223.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram219_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram223_run box36647_1_gram223_left_eq box36647_1_gram223_right_eq box36647_1_gram224_checked box36647_1_gram227_checked

def box36647_1_gram219 : Tree 11 := .split 2 0x92767652 4 5 (39569293513950) box36647_1_gram220 box36647_1_gram223
private theorem box36647_1_gram219_checked : box36647_1_gram219.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram209_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram219_run box36647_1_gram219_left_eq box36647_1_gram219_right_eq box36647_1_gram220_checked box36647_1_gram223_checked

def box36647_1_gram209 : Tree 11 := .split 0 0x0 5 6 (91405350363414) box36647_1_gram210 box36647_1_gram219
theorem box36647_1_gram209_checked : box36647_1_gram209.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram209_run box36647_1_gram209_left_eq box36647_1_gram209_right_eq box36647_1_gram210_checked box36647_1_gram219_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
