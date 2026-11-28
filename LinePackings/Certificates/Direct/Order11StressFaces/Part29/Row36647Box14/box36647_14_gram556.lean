module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram518_right.bind (run row36647Orientation.signs 2 0x42977465))).map Grid.toRows)
private def box36647_14_gram556_run0 : Option (Grid 11) := box36647_14_gram556_run0Rows.map Grid.ofRows
private theorem box36647_14_gram556_run0_eq : (box36647_14_gram518_right.bind (run row36647Orientation.signs 2 0x42977465)) = box36647_14_gram556_run0 := by decide +kernel

private theorem box36647_14_gram556_run : box36647_14_gram518_right.bind (run row36647Orientation.signs 2 0x42977465) = box36647_14_gram556_run0 :=
  box36647_14_gram556_run0_eq

private def box36647_14_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram556_run0 0 0 4 5 (15741129565987) false).map Grid.toRows)
private def box36647_14_gram556_left : Option (Grid 11) := box36647_14_gram556_leftRows.map Grid.ofRows
private theorem box36647_14_gram556_left_eq : splitChild? row36647Orientation.signs box36647_14_gram556_run0 0 0 4 5 (15741129565987) false = box36647_14_gram556_left := by decide +kernel

private def box36647_14_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram556_run0 0 0 4 5 (15741129565987) true).map Grid.toRows)
private def box36647_14_gram556_right : Option (Grid 11) := box36647_14_gram556_rightRows.map Grid.ofRows
private theorem box36647_14_gram556_right_eq : splitChild? row36647Orientation.signs box36647_14_gram556_run0 0 0 4 5 (15741129565987) true = box36647_14_gram556_right := by decide +kernel

private def box36647_14_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram556_left.bind (run row36647Orientation.signs 8 0x506260525061904182306175537440519276427676a543759854a0625062a7526052506185a682a66175a2657165659461949564915450626052a45174515041))).map Grid.toRows)
private def box36647_14_gram557_run0 : Option (Grid 11) := box36647_14_gram557_run0Rows.map Grid.ofRows
private theorem box36647_14_gram557_run0_eq : (box36647_14_gram556_left.bind (run row36647Orientation.signs 8 0x506260525061904182306175537440519276427676a543759854a0625062a7526052506185a682a66175a2657165659461949564915450626052a45174515041)) = box36647_14_gram557_run0 := by decide +kernel

private def box36647_14_gram557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram557_run0.bind (run row36647Orientation.signs 8 0x506260525061904182306175537440519276427676a543759854a0625062a7526052506185a682a66175a26571656594))).map Grid.toRows)
private def box36647_14_gram557_run8 : Option (Grid 11) := box36647_14_gram557_run8Rows.map Grid.ofRows
private theorem box36647_14_gram557_run8_eq : (box36647_14_gram557_run0.bind (run row36647Orientation.signs 8 0x506260525061904182306175537440519276427676a543759854a0625062a7526052506185a682a66175a26571656594)) = box36647_14_gram557_run8 := by decide +kernel

private def box36647_14_gram557_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram557_run8.bind (run row36647Orientation.signs 8 0x506260525061904182306175537440519276427676a543759854a0625062a752))).map Grid.toRows)
private def box36647_14_gram557_run16 : Option (Grid 11) := box36647_14_gram557_run16Rows.map Grid.ofRows
private theorem box36647_14_gram557_run16_eq : (box36647_14_gram557_run8.bind (run row36647Orientation.signs 8 0x506260525061904182306175537440519276427676a543759854a0625062a752)) = box36647_14_gram557_run16 := by decide +kernel

private def box36647_14_gram557_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram557_run16.bind (run row36647Orientation.signs 8 0x50626052506190418230617553744051))).map Grid.toRows)
private def box36647_14_gram557_run24 : Option (Grid 11) := box36647_14_gram557_run24Rows.map Grid.ofRows
private theorem box36647_14_gram557_run24_eq : (box36647_14_gram557_run16.bind (run row36647Orientation.signs 8 0x50626052506190418230617553744051)) = box36647_14_gram557_run24 := by decide +kernel

private theorem box36647_14_gram557_run : box36647_14_gram556_left.bind (run row36647Orientation.signs 32 0x506260525061904182306175537440519276427676a543759854a0625062a7526052506185a682a66175a2657165659461949564915450626052a45174515041) = box36647_14_gram557_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x506260525061904182306175537440519276427676a543759854a0625062a7526052506185a682a66175a2657165659461949564915450626052a45174515041 box36647_14_gram557_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x506260525061904182306175537440519276427676a543759854a0625062a7526052506185a682a66175a26571656594 box36647_14_gram557_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x506260525061904182306175537440519276427676a543759854a0625062a752 box36647_14_gram557_run16_eq (box36647_14_gram557_run24_eq)))

private def box36647_14_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram557_run24 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram557_left : Option (Grid 11) := box36647_14_gram557_leftRows.map Grid.ofRows
private theorem box36647_14_gram557_left_eq : splitChild? row36647Orientation.signs box36647_14_gram557_run24 0 0 4 6 (-188337404563329) false = box36647_14_gram557_left := by decide +kernel

private def box36647_14_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram557_run24 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram557_right : Option (Grid 11) := box36647_14_gram557_rightRows.map Grid.ofRows
private theorem box36647_14_gram557_right_eq : splitChild? row36647Orientation.signs box36647_14_gram557_run24 0 0 4 6 (-188337404563329) true = box36647_14_gram557_right := by decide +kernel

private def box36647_14_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram557_left.bind (run row36647Orientation.signs 8 0x914090a840a88095a475a96498549054a083a07280725062a75260528742a3615061704185a982a974963176a49580956175a7657465a2654265716565946194a96495646354))).map Grid.toRows)
private def box36647_14_gram558_run0 : Option (Grid 11) := box36647_14_gram558_run0Rows.map Grid.ofRows
private theorem box36647_14_gram558_run0_eq : (box36647_14_gram557_left.bind (run row36647Orientation.signs 8 0x914090a840a88095a475a96498549054a083a07280725062a75260528742a3615061704185a982a974963176a49580956175a7657465a2654265716565946194a96495646354)) = box36647_14_gram558_run0 := by decide +kernel

private def box36647_14_gram558_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram558_run0.bind (run row36647Orientation.signs 8 0x914090a840a88095a475a96498549054a083a07280725062a75260528742a3615061704185a982a974963176a49580956175a7657465))).map Grid.toRows)
private def box36647_14_gram558_run8 : Option (Grid 11) := box36647_14_gram558_run8Rows.map Grid.ofRows
private theorem box36647_14_gram558_run8_eq : (box36647_14_gram558_run0.bind (run row36647Orientation.signs 8 0x914090a840a88095a475a96498549054a083a07280725062a75260528742a3615061704185a982a974963176a49580956175a7657465)) = box36647_14_gram558_run8 := by decide +kernel

private def box36647_14_gram558_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram558_run8.bind (run row36647Orientation.signs 8 0x914090a840a88095a475a96498549054a083a07280725062a75260528742a3615061704185a9))).map Grid.toRows)
private def box36647_14_gram558_run16 : Option (Grid 11) := box36647_14_gram558_run16Rows.map Grid.ofRows
private theorem box36647_14_gram558_run16_eq : (box36647_14_gram558_run8.bind (run row36647Orientation.signs 8 0x914090a840a88095a475a96498549054a083a07280725062a75260528742a3615061704185a9)) = box36647_14_gram558_run16 := by decide +kernel

private def box36647_14_gram558_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram558_run16.bind (run row36647Orientation.signs 8 0x914090a840a88095a475a96498549054a083a0728072))).map Grid.toRows)
private def box36647_14_gram558_run24 : Option (Grid 11) := box36647_14_gram558_run24Rows.map Grid.ofRows
private theorem box36647_14_gram558_run24_eq : (box36647_14_gram558_run16.bind (run row36647Orientation.signs 8 0x914090a840a88095a475a96498549054a083a0728072)) = box36647_14_gram558_run24 := by decide +kernel

private def box36647_14_gram558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram558_run24.bind (run row36647Orientation.signs 3 0x914090a840a8))).map Grid.toRows)
private def box36647_14_gram558_run32 : Option (Grid 11) := box36647_14_gram558_run32Rows.map Grid.ofRows
private theorem box36647_14_gram558_run32_eq : (box36647_14_gram558_run24.bind (run row36647Orientation.signs 3 0x914090a840a8)) = box36647_14_gram558_run32 := by decide +kernel

private theorem box36647_14_gram558_run : box36647_14_gram557_left.bind (run row36647Orientation.signs 35 0x914090a840a88095a475a96498549054a083a07280725062a75260528742a3615061704185a982a974963176a49580956175a7657465a2654265716565946194a96495646354) = box36647_14_gram558_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x914090a840a88095a475a96498549054a083a07280725062a75260528742a3615061704185a982a974963176a49580956175a7657465a2654265716565946194a96495646354 box36647_14_gram558_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x914090a840a88095a475a96498549054a083a07280725062a75260528742a3615061704185a982a974963176a49580956175a7657465 box36647_14_gram558_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x914090a840a88095a475a96498549054a083a07280725062a75260528742a3615061704185a9 box36647_14_gram558_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x914090a840a88095a475a96498549054a083a0728072 box36647_14_gram558_run24_eq (box36647_14_gram558_run32_eq))))

def box36647_14_gram558 : Tree 11 := .close 35 0x914090a840a88095a475a96498549054a083a07280725062a75260528742a3615061704185a982a974963176a49580956175a7657465a2654265716565946194a96495646354
private theorem box36647_14_gram558_checked : box36647_14_gram558.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram557_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram558_run (by decide +kernel)

private def box36647_14_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram557_right.bind (run row36647Orientation.signs 8 0x82a992a8823032a1317663545374985443823270823085a982a94296a9649854925432a1706142963176a4656354925485a943a84296a495a964925460525061a32132704296427631762176a4956194a96492549154815480546372706185a97496a4958095a9649564))).map Grid.toRows)
private def box36647_14_gram559_run0 : Option (Grid 11) := box36647_14_gram559_run0Rows.map Grid.ofRows
private theorem box36647_14_gram559_run0_eq : (box36647_14_gram557_right.bind (run row36647Orientation.signs 8 0x82a992a8823032a1317663545374985443823270823085a982a94296a9649854925432a1706142963176a4656354925485a943a84296a495a964925460525061a32132704296427631762176a4956194a96492549154815480546372706185a97496a4958095a9649564)) = box36647_14_gram559_run0 := by decide +kernel

private def box36647_14_gram559_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram559_run0.bind (run row36647Orientation.signs 8 0x82a992a8823032a1317663545374985443823270823085a982a94296a9649854925432a1706142963176a4656354925485a943a84296a495a964925460525061a32132704296427631762176a4956194a9649254915481548054))).map Grid.toRows)
private def box36647_14_gram559_run8 : Option (Grid 11) := box36647_14_gram559_run8Rows.map Grid.ofRows
private theorem box36647_14_gram559_run8_eq : (box36647_14_gram559_run0.bind (run row36647Orientation.signs 8 0x82a992a8823032a1317663545374985443823270823085a982a94296a9649854925432a1706142963176a4656354925485a943a84296a495a964925460525061a32132704296427631762176a4956194a9649254915481548054)) = box36647_14_gram559_run8 := by decide +kernel

private def box36647_14_gram559_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram559_run8.bind (run row36647Orientation.signs 8 0x82a992a8823032a1317663545374985443823270823085a982a94296a9649854925432a1706142963176a4656354925485a943a84296a495a964925460525061a3213270429642763176))).map Grid.toRows)
private def box36647_14_gram559_run16 : Option (Grid 11) := box36647_14_gram559_run16Rows.map Grid.ofRows
private theorem box36647_14_gram559_run16_eq : (box36647_14_gram559_run8.bind (run row36647Orientation.signs 8 0x82a992a8823032a1317663545374985443823270823085a982a94296a9649854925432a1706142963176a4656354925485a943a84296a495a964925460525061a3213270429642763176)) = box36647_14_gram559_run16 := by decide +kernel

private def box36647_14_gram559_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram559_run16.bind (run row36647Orientation.signs 8 0x82a992a8823032a1317663545374985443823270823085a982a94296a9649854925432a1706142963176a4656354925485a943a84296a495a964))).map Grid.toRows)
private def box36647_14_gram559_run24 : Option (Grid 11) := box36647_14_gram559_run24Rows.map Grid.ofRows
private theorem box36647_14_gram559_run24_eq : (box36647_14_gram559_run16.bind (run row36647Orientation.signs 8 0x82a992a8823032a1317663545374985443823270823085a982a94296a9649854925432a1706142963176a4656354925485a943a84296a495a964)) = box36647_14_gram559_run24 := by decide +kernel

private def box36647_14_gram559_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram559_run24.bind (run row36647Orientation.signs 8 0x82a992a8823032a1317663545374985443823270823085a982a94296a9649854925432a1706142963176))).map Grid.toRows)
private def box36647_14_gram559_run32 : Option (Grid 11) := box36647_14_gram559_run32Rows.map Grid.ofRows
private theorem box36647_14_gram559_run32_eq : (box36647_14_gram559_run24.bind (run row36647Orientation.signs 8 0x82a992a8823032a1317663545374985443823270823085a982a94296a9649854925432a1706142963176)) = box36647_14_gram559_run32 := by decide +kernel

private def box36647_14_gram559_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram559_run32.bind (run row36647Orientation.signs 8 0x82a992a8823032a1317663545374985443823270823085a982a9))).map Grid.toRows)
private def box36647_14_gram559_run40 : Option (Grid 11) := box36647_14_gram559_run40Rows.map Grid.ofRows
private theorem box36647_14_gram559_run40_eq : (box36647_14_gram559_run32.bind (run row36647Orientation.signs 8 0x82a992a8823032a1317663545374985443823270823085a982a9)) = box36647_14_gram559_run40 := by decide +kernel

private def box36647_14_gram559_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram559_run40.bind (run row36647Orientation.signs 5 0x82a992a8823032a13176))).map Grid.toRows)
private def box36647_14_gram559_run48 : Option (Grid 11) := box36647_14_gram559_run48Rows.map Grid.ofRows
private theorem box36647_14_gram559_run48_eq : (box36647_14_gram559_run40.bind (run row36647Orientation.signs 5 0x82a992a8823032a13176)) = box36647_14_gram559_run48 := by decide +kernel

private theorem box36647_14_gram559_run : box36647_14_gram557_right.bind (run row36647Orientation.signs 53 0x82a992a8823032a1317663545374985443823270823085a982a94296a9649854925432a1706142963176a4656354925485a943a84296a495a964925460525061a32132704296427631762176a4956194a96492549154815480546372706185a97496a4958095a9649564) = box36647_14_gram559_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x82a992a8823032a1317663545374985443823270823085a982a94296a9649854925432a1706142963176a4656354925485a943a84296a495a964925460525061a32132704296427631762176a4956194a96492549154815480546372706185a97496a4958095a9649564 box36647_14_gram559_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x82a992a8823032a1317663545374985443823270823085a982a94296a9649854925432a1706142963176a4656354925485a943a84296a495a964925460525061a32132704296427631762176a4956194a9649254915481548054 box36647_14_gram559_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x82a992a8823032a1317663545374985443823270823085a982a94296a9649854925432a1706142963176a4656354925485a943a84296a495a964925460525061a3213270429642763176 box36647_14_gram559_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x82a992a8823032a1317663545374985443823270823085a982a94296a9649854925432a1706142963176a4656354925485a943a84296a495a964 box36647_14_gram559_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x82a992a8823032a1317663545374985443823270823085a982a94296a9649854925432a1706142963176 box36647_14_gram559_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x82a992a8823032a1317663545374985443823270823085a982a9 box36647_14_gram559_run40_eq (box36647_14_gram559_run48_eq))))))

private def box36647_14_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram559_run48 0 0 5 6 (185394239139266) false).map Grid.toRows)
private def box36647_14_gram559_left : Option (Grid 11) := box36647_14_gram559_leftRows.map Grid.ofRows
private theorem box36647_14_gram559_left_eq : splitChild? row36647Orientation.signs box36647_14_gram559_run48 0 0 5 6 (185394239139266) false = box36647_14_gram559_left := by decide +kernel

private def box36647_14_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram559_run48 0 0 5 6 (185394239139266) true).map Grid.toRows)
private def box36647_14_gram559_right : Option (Grid 11) := box36647_14_gram559_rightRows.map Grid.ofRows
private theorem box36647_14_gram559_right_eq : splitChild? row36647Orientation.signs box36647_14_gram559_run48 0 0 5 6 (185394239139266) true = box36647_14_gram559_right := by decide +kernel

private def box36647_14_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram559_left.bind (run row36647Orientation.signs 8 0x40a880954095908585a4a482a0725062a45282a942a8a765a465a2654265))).map Grid.toRows)
private def box36647_14_gram560_run0 : Option (Grid 11) := box36647_14_gram560_run0Rows.map Grid.ofRows
private theorem box36647_14_gram560_run0_eq : (box36647_14_gram559_left.bind (run row36647Orientation.signs 8 0x40a880954095908585a4a482a0725062a45282a942a8a765a465a2654265)) = box36647_14_gram560_run0 := by decide +kernel

private def box36647_14_gram560_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram560_run0.bind (run row36647Orientation.signs 7 0x40a880954095908585a4a482a072))).map Grid.toRows)
private def box36647_14_gram560_run8 : Option (Grid 11) := box36647_14_gram560_run8Rows.map Grid.ofRows
private theorem box36647_14_gram560_run8_eq : (box36647_14_gram560_run0.bind (run row36647Orientation.signs 7 0x40a880954095908585a4a482a072)) = box36647_14_gram560_run8 := by decide +kernel

private theorem box36647_14_gram560_run : box36647_14_gram559_left.bind (run row36647Orientation.signs 15 0x40a880954095908585a4a482a0725062a45282a942a8a765a465a2654265) = box36647_14_gram560_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x40a880954095908585a4a482a0725062a45282a942a8a765a465a2654265 box36647_14_gram560_run0_eq (box36647_14_gram560_run8_eq)

def box36647_14_gram560 : Tree 11 := .close 15 0x40a880954095908585a4a482a0725062a45282a942a8a765a465a2654265
private theorem box36647_14_gram560_checked : box36647_14_gram560.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram559_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram560_run (by decide +kernel)

private def box36647_14_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram559_right.bind (run row36647Orientation.signs 8 0x7082807287427041821082a992a842a881a64296927672a58095a475a1756175a765a4657465a265716595645062))).map Grid.toRows)
private def box36647_14_gram561_run0 : Option (Grid 11) := box36647_14_gram561_run0Rows.map Grid.ofRows
private theorem box36647_14_gram561_run0_eq : (box36647_14_gram559_right.bind (run row36647Orientation.signs 8 0x7082807287427041821082a992a842a881a64296927672a58095a475a1756175a765a4657465a265716595645062)) = box36647_14_gram561_run0 := by decide +kernel

private def box36647_14_gram561_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram561_run0.bind (run row36647Orientation.signs 8 0x7082807287427041821082a992a842a881a64296927672a58095a475a175))).map Grid.toRows)
private def box36647_14_gram561_run8 : Option (Grid 11) := box36647_14_gram561_run8Rows.map Grid.ofRows
private theorem box36647_14_gram561_run8_eq : (box36647_14_gram561_run0.bind (run row36647Orientation.signs 8 0x7082807287427041821082a992a842a881a64296927672a58095a475a175)) = box36647_14_gram561_run8 := by decide +kernel

private def box36647_14_gram561_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram561_run8.bind (run row36647Orientation.signs 7 0x7082807287427041821082a992a8))).map Grid.toRows)
private def box36647_14_gram561_run16 : Option (Grid 11) := box36647_14_gram561_run16Rows.map Grid.ofRows
private theorem box36647_14_gram561_run16_eq : (box36647_14_gram561_run8.bind (run row36647Orientation.signs 7 0x7082807287427041821082a992a8)) = box36647_14_gram561_run16 := by decide +kernel

private theorem box36647_14_gram561_run : box36647_14_gram559_right.bind (run row36647Orientation.signs 23 0x7082807287427041821082a992a842a881a64296927672a58095a475a1756175a765a4657465a265716595645062) = box36647_14_gram561_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x7082807287427041821082a992a842a881a64296927672a58095a475a1756175a765a4657465a265716595645062 box36647_14_gram561_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x7082807287427041821082a992a842a881a64296927672a58095a475a175 box36647_14_gram561_run8_eq (box36647_14_gram561_run16_eq))

def box36647_14_gram561 : Tree 11 := .close 23 0x7082807287427041821082a992a842a881a64296927672a58095a475a1756175a765a4657465a265716595645062
private theorem box36647_14_gram561_checked : box36647_14_gram561.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram559_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram561_run (by decide +kernel)

def box36647_14_gram559 : Tree 11 := .split 53 0x82a992a8823032a1317663545374985443823270823085a982a94296a9649854925432a1706142963176a4656354925485a943a84296a495a964925460525061a32132704296427631762176a4956194a96492549154815480546372706185a97496a4958095a9649564 5 6 (185394239139266) box36647_14_gram560 box36647_14_gram561
private theorem box36647_14_gram559_checked : box36647_14_gram559.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram557_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram559_run box36647_14_gram559_left_eq box36647_14_gram559_right_eq box36647_14_gram560_checked box36647_14_gram561_checked

def box36647_14_gram557 : Tree 11 := .split 32 0x506260525061904182306175537440519276427676a543759854a0625062a7526052506185a682a66175a2657165659461949564915450626052a45174515041 4 6 (-188337404563329) box36647_14_gram558 box36647_14_gram559
private theorem box36647_14_gram557_checked : box36647_14_gram557.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram556_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram557_run box36647_14_gram557_left_eq box36647_14_gram557_right_eq box36647_14_gram558_checked box36647_14_gram559_checked

private def box36647_14_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram556_right.bind (run row36647Orientation.signs 8 0x749676a59154a75282a6a265659495648154))).map Grid.toRows)
private def box36647_14_gram562_run0 : Option (Grid 11) := box36647_14_gram562_run0Rows.map Grid.ofRows
private theorem box36647_14_gram562_run0_eq : (box36647_14_gram556_right.bind (run row36647Orientation.signs 8 0x749676a59154a75282a6a265659495648154)) = box36647_14_gram562_run0 := by decide +kernel

private def box36647_14_gram562_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram562_run0.bind (run row36647Orientation.signs 1 0x7496))).map Grid.toRows)
private def box36647_14_gram562_run8 : Option (Grid 11) := box36647_14_gram562_run8Rows.map Grid.ofRows
private theorem box36647_14_gram562_run8_eq : (box36647_14_gram562_run0.bind (run row36647Orientation.signs 1 0x7496)) = box36647_14_gram562_run8 := by decide +kernel

private theorem box36647_14_gram562_run : box36647_14_gram556_right.bind (run row36647Orientation.signs 9 0x749676a59154a75282a6a265659495648154) = box36647_14_gram562_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x749676a59154a75282a6a265659495648154 box36647_14_gram562_run0_eq (box36647_14_gram562_run8_eq)

private def box36647_14_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram562_run8 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram562_left : Option (Grid 11) := box36647_14_gram562_leftRows.map Grid.ofRows
private theorem box36647_14_gram562_left_eq : splitChild? row36647Orientation.signs box36647_14_gram562_run8 0 0 4 6 (-188337404563329) false = box36647_14_gram562_left := by decide +kernel

private def box36647_14_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram562_run8 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram562_right : Option (Grid 11) := box36647_14_gram562_rightRows.map Grid.ofRows
private theorem box36647_14_gram562_right_eq : splitChild? row36647Orientation.signs box36647_14_gram562_run8 0 0 4 6 (-188337404563329) true = box36647_14_gram562_right := by decide +kernel

private def box36647_14_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram562_left.bind (run row36647Orientation.signs 6 0x749676946497749674657654))).map Grid.toRows)
private def box36647_14_gram563_run0 : Option (Grid 11) := box36647_14_gram563_run0Rows.map Grid.ofRows
private theorem box36647_14_gram563_run0_eq : (box36647_14_gram562_left.bind (run row36647Orientation.signs 6 0x749676946497749674657654)) = box36647_14_gram563_run0 := by decide +kernel

private theorem box36647_14_gram563_run : box36647_14_gram562_left.bind (run row36647Orientation.signs 6 0x749676946497749674657654) = box36647_14_gram563_run0 :=
  box36647_14_gram563_run0_eq

def box36647_14_gram563 : Tree 11 := .close 6 0x749676946497749674657654
private theorem box36647_14_gram563_checked : box36647_14_gram563.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram562_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram563_run (by decide +kernel)

private def box36647_14_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram562_right.bind (run row36647Orientation.signs 8 0x40a8a0655084a052605250424081405185418120821082a9509842969276819580959854925485a9a49550626052a961a06150619051619498549154506260525061425185a6427621766194a9649564))).map Grid.toRows)
private def box36647_14_gram564_run0 : Option (Grid 11) := box36647_14_gram564_run0Rows.map Grid.ofRows
private theorem box36647_14_gram564_run0_eq : (box36647_14_gram562_right.bind (run row36647Orientation.signs 8 0x40a8a0655084a052605250424081405185418120821082a9509842969276819580959854925485a9a49550626052a961a06150619051619498549154506260525061425185a6427621766194a9649564)) = box36647_14_gram564_run0 := by decide +kernel

private def box36647_14_gram564_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram564_run0.bind (run row36647Orientation.signs 8 0x40a8a0655084a052605250424081405185418120821082a9509842969276819580959854925485a9a49550626052a961a0615061905161949854915450626052))).map Grid.toRows)
private def box36647_14_gram564_run8 : Option (Grid 11) := box36647_14_gram564_run8Rows.map Grid.ofRows
private theorem box36647_14_gram564_run8_eq : (box36647_14_gram564_run0.bind (run row36647Orientation.signs 8 0x40a8a0655084a052605250424081405185418120821082a9509842969276819580959854925485a9a49550626052a961a0615061905161949854915450626052)) = box36647_14_gram564_run8 := by decide +kernel

private def box36647_14_gram564_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram564_run8.bind (run row36647Orientation.signs 8 0x40a8a0655084a052605250424081405185418120821082a9509842969276819580959854925485a9a49550626052a961))).map Grid.toRows)
private def box36647_14_gram564_run16 : Option (Grid 11) := box36647_14_gram564_run16Rows.map Grid.ofRows
private theorem box36647_14_gram564_run16_eq : (box36647_14_gram564_run8.bind (run row36647Orientation.signs 8 0x40a8a0655084a052605250424081405185418120821082a9509842969276819580959854925485a9a49550626052a961)) = box36647_14_gram564_run16 := by decide +kernel

private def box36647_14_gram564_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram564_run16.bind (run row36647Orientation.signs 8 0x40a8a0655084a052605250424081405185418120821082a95098429692768195))).map Grid.toRows)
private def box36647_14_gram564_run24 : Option (Grid 11) := box36647_14_gram564_run24Rows.map Grid.ofRows
private theorem box36647_14_gram564_run24_eq : (box36647_14_gram564_run16.bind (run row36647Orientation.signs 8 0x40a8a0655084a052605250424081405185418120821082a95098429692768195)) = box36647_14_gram564_run24 := by decide +kernel

private def box36647_14_gram564_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram564_run24.bind (run row36647Orientation.signs 8 0x40a8a0655084a0526052504240814051))).map Grid.toRows)
private def box36647_14_gram564_run32 : Option (Grid 11) := box36647_14_gram564_run32Rows.map Grid.ofRows
private theorem box36647_14_gram564_run32_eq : (box36647_14_gram564_run24.bind (run row36647Orientation.signs 8 0x40a8a0655084a0526052504240814051)) = box36647_14_gram564_run32 := by decide +kernel

private theorem box36647_14_gram564_run : box36647_14_gram562_right.bind (run row36647Orientation.signs 40 0x40a8a0655084a052605250424081405185418120821082a9509842969276819580959854925485a9a49550626052a961a06150619051619498549154506260525061425185a6427621766194a9649564) = box36647_14_gram564_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x40a8a0655084a052605250424081405185418120821082a9509842969276819580959854925485a9a49550626052a961a06150619051619498549154506260525061425185a6427621766194a9649564 box36647_14_gram564_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x40a8a0655084a052605250424081405185418120821082a9509842969276819580959854925485a9a49550626052a961a0615061905161949854915450626052 box36647_14_gram564_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x40a8a0655084a052605250424081405185418120821082a9509842969276819580959854925485a9a49550626052a961 box36647_14_gram564_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x40a8a0655084a052605250424081405185418120821082a95098429692768195 box36647_14_gram564_run24_eq (box36647_14_gram564_run32_eq))))

def box36647_14_gram564 : Tree 11 := .close 40 0x40a8a0655084a052605250424081405185418120821082a9509842969276819580959854925485a9a49550626052a961a06150619051619498549154506260525061425185a6427621766194a9649564
private theorem box36647_14_gram564_checked : box36647_14_gram564.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram562_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram564_run (by decide +kernel)

def box36647_14_gram562 : Tree 11 := .split 9 0x749676a59154a75282a6a265659495648154 4 6 (-188337404563329) box36647_14_gram563 box36647_14_gram564
private theorem box36647_14_gram562_checked : box36647_14_gram562.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram556_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram562_run box36647_14_gram562_left_eq box36647_14_gram562_right_eq box36647_14_gram563_checked box36647_14_gram564_checked

def box36647_14_gram556 : Tree 11 := .split 2 0x42977465 4 5 (15741129565987) box36647_14_gram557 box36647_14_gram562
theorem box36647_14_gram556_checked : box36647_14_gram556.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram518_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram556_run box36647_14_gram556_left_eq box36647_14_gram556_right_eq box36647_14_gram557_checked box36647_14_gram562_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
