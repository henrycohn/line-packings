module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_9_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram104_left.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_9_gram105_run0 : Option (Grid 11) := box36647_9_gram105_run0Rows.map Grid.ofRows
private theorem box36647_9_gram105_run0_eq : (box36647_9_gram104_left.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_9_gram105_run0 := by decide +kernel

private theorem box36647_9_gram105_run : box36647_9_gram104_left.bind (run row36647Orientation.signs 2 0x91549564) = box36647_9_gram105_run0 :=
  box36647_9_gram105_run0_eq

private def box36647_9_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram105_run0 0 0 5 6 (72774703502950) false).map Grid.toRows)
private def box36647_9_gram105_left : Option (Grid 11) := box36647_9_gram105_leftRows.map Grid.ofRows
private theorem box36647_9_gram105_left_eq : splitChild? row36647Orientation.signs box36647_9_gram105_run0 0 0 5 6 (72774703502950) false = box36647_9_gram105_left := by decide +kernel

private def box36647_9_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram105_run0 0 0 5 6 (72774703502950) true).map Grid.toRows)
private def box36647_9_gram105_right : Option (Grid 11) := box36647_9_gram105_rightRows.map Grid.ofRows
private theorem box36647_9_gram105_right_eq : splitChild? row36647Orientation.signs box36647_9_gram105_run0 0 0 5 6 (72774703502950) true = box36647_9_gram105_right := by decide +kernel

private def box36647_9_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram105_left.bind (run row36647Orientation.signs 8 0x615221a6615221a6615221a661949154a2659564))).map Grid.toRows)
private def box36647_9_gram106_run0 : Option (Grid 11) := box36647_9_gram106_run0Rows.map Grid.ofRows
private theorem box36647_9_gram106_run0_eq : (box36647_9_gram105_left.bind (run row36647Orientation.signs 8 0x615221a6615221a6615221a661949154a2659564)) = box36647_9_gram106_run0 := by decide +kernel

private def box36647_9_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram106_run0.bind (run row36647Orientation.signs 2 0x615221a6))).map Grid.toRows)
private def box36647_9_gram106_run8 : Option (Grid 11) := box36647_9_gram106_run8Rows.map Grid.ofRows
private theorem box36647_9_gram106_run8_eq : (box36647_9_gram106_run0.bind (run row36647Orientation.signs 2 0x615221a6)) = box36647_9_gram106_run8 := by decide +kernel

private theorem box36647_9_gram106_run : box36647_9_gram105_left.bind (run row36647Orientation.signs 10 0x615221a6615221a6615221a661949154a2659564) = box36647_9_gram106_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x615221a6615221a6615221a661949154a2659564 box36647_9_gram106_run0_eq (box36647_9_gram106_run8_eq)

private def box36647_9_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram106_run8 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram106_left : Option (Grid 11) := box36647_9_gram106_leftRows.map Grid.ofRows
private theorem box36647_9_gram106_left_eq : splitChild? row36647Orientation.signs box36647_9_gram106_run8 0 0 4 6 (-173368048372835) false = box36647_9_gram106_left := by decide +kernel

private def box36647_9_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram106_run8 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram106_right : Option (Grid 11) := box36647_9_gram106_rightRows.map Grid.ofRows
private theorem box36647_9_gram106_right_eq : splitChild? row36647Orientation.signs box36647_9_gram106_run8 0 0 4 6 (-173368048372835) true = box36647_9_gram106_right := by decide +kernel

private def box36647_9_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram106_left.bind (run row36647Orientation.signs 8 0x3210312032103120321031203210312032103120a496216586946154))).map Grid.toRows)
private def box36647_9_gram107_run0 : Option (Grid 11) := box36647_9_gram107_run0Rows.map Grid.ofRows
private theorem box36647_9_gram107_run0_eq : (box36647_9_gram106_left.bind (run row36647Orientation.signs 8 0x3210312032103120321031203210312032103120a496216586946154)) = box36647_9_gram107_run0 := by decide +kernel

private def box36647_9_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram107_run0.bind (run row36647Orientation.signs 6 0x321031203210312032103120))).map Grid.toRows)
private def box36647_9_gram107_run8 : Option (Grid 11) := box36647_9_gram107_run8Rows.map Grid.ofRows
private theorem box36647_9_gram107_run8_eq : (box36647_9_gram107_run0.bind (run row36647Orientation.signs 6 0x321031203210312032103120)) = box36647_9_gram107_run8 := by decide +kernel

private theorem box36647_9_gram107_run : box36647_9_gram106_left.bind (run row36647Orientation.signs 14 0x3210312032103120321031203210312032103120a496216586946154) = box36647_9_gram107_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x3210312032103120321031203210312032103120a496216586946154 box36647_9_gram107_run0_eq (box36647_9_gram107_run8_eq)

private def box36647_9_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram107_run8 0 0 4 5 (60200535394214) false).map Grid.toRows)
private def box36647_9_gram107_left : Option (Grid 11) := box36647_9_gram107_leftRows.map Grid.ofRows
private theorem box36647_9_gram107_left_eq : splitChild? row36647Orientation.signs box36647_9_gram107_run8 0 0 4 5 (60200535394214) false = box36647_9_gram107_left := by decide +kernel

private def box36647_9_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram107_run8 0 0 4 5 (60200535394214) true).map Grid.toRows)
private def box36647_9_gram107_right : Option (Grid 11) := box36647_9_gram107_rightRows.map Grid.ofRows
private theorem box36647_9_gram107_right_eq : splitChild? row36647Orientation.signs box36647_9_gram107_run8 0 0 4 5 (60200535394214) true = box36647_9_gram107_right := by decide +kernel

private def box36647_9_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram107_left.bind (run row36647Orientation.signs 4 0x9154749595644251))).map Grid.toRows)
private def box36647_9_gram108_run0 : Option (Grid 11) := box36647_9_gram108_run0Rows.map Grid.ofRows
private theorem box36647_9_gram108_run0_eq : (box36647_9_gram107_left.bind (run row36647Orientation.signs 4 0x9154749595644251)) = box36647_9_gram108_run0 := by decide +kernel

private theorem box36647_9_gram108_run : box36647_9_gram107_left.bind (run row36647Orientation.signs 4 0x9154749595644251) = box36647_9_gram108_run0 :=
  box36647_9_gram108_run0_eq

private def box36647_9_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram108_run0 0 0 5 6 (60200535394214) false).map Grid.toRows)
private def box36647_9_gram108_left : Option (Grid 11) := box36647_9_gram108_leftRows.map Grid.ofRows
private theorem box36647_9_gram108_left_eq : splitChild? row36647Orientation.signs box36647_9_gram108_run0 0 0 5 6 (60200535394214) false = box36647_9_gram108_left := by decide +kernel

private def box36647_9_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram108_run0 0 0 5 6 (60200535394214) true).map Grid.toRows)
private def box36647_9_gram108_right : Option (Grid 11) := box36647_9_gram108_rightRows.map Grid.ofRows
private theorem box36647_9_gram108_right_eq : splitChild? row36647Orientation.signs box36647_9_gram108_run0 0 0 5 6 (60200535394214) true = box36647_9_gram108_right := by decide +kernel

private def box36647_9_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram108_left.bind (run row36647Orientation.signs 8 0x7254827374928742725474927254749282a686a49254a062605240515021a465a26542652165956461546152))).map Grid.toRows)
private def box36647_9_gram109_run0 : Option (Grid 11) := box36647_9_gram109_run0Rows.map Grid.ofRows
private theorem box36647_9_gram109_run0_eq : (box36647_9_gram108_left.bind (run row36647Orientation.signs 8 0x7254827374928742725474927254749282a686a49254a062605240515021a465a26542652165956461546152)) = box36647_9_gram109_run0 := by decide +kernel

private def box36647_9_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram109_run0.bind (run row36647Orientation.signs 8 0x7254827374928742725474927254749282a686a49254a06260524051))).map Grid.toRows)
private def box36647_9_gram109_run8 : Option (Grid 11) := box36647_9_gram109_run8Rows.map Grid.ofRows
private theorem box36647_9_gram109_run8_eq : (box36647_9_gram109_run0.bind (run row36647Orientation.signs 8 0x7254827374928742725474927254749282a686a49254a06260524051)) = box36647_9_gram109_run8 := by decide +kernel

private def box36647_9_gram109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram109_run8.bind (run row36647Orientation.signs 6 0x725482737492874272547492))).map Grid.toRows)
private def box36647_9_gram109_run16 : Option (Grid 11) := box36647_9_gram109_run16Rows.map Grid.ofRows
private theorem box36647_9_gram109_run16_eq : (box36647_9_gram109_run8.bind (run row36647Orientation.signs 6 0x725482737492874272547492)) = box36647_9_gram109_run16 := by decide +kernel

private theorem box36647_9_gram109_run : box36647_9_gram108_left.bind (run row36647Orientation.signs 22 0x7254827374928742725474927254749282a686a49254a062605240515021a465a26542652165956461546152) = box36647_9_gram109_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x7254827374928742725474927254749282a686a49254a062605240515021a465a26542652165956461546152 box36647_9_gram109_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x7254827374928742725474927254749282a686a49254a06260524051 box36647_9_gram109_run8_eq (box36647_9_gram109_run16_eq))

private def box36647_9_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram109_run16 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram109_left : Option (Grid 11) := box36647_9_gram109_leftRows.map Grid.ofRows
private theorem box36647_9_gram109_left_eq : splitChild? row36647Orientation.signs box36647_9_gram109_run16 0 0 4 6 (-185942216481570) false = box36647_9_gram109_left := by decide +kernel

private def box36647_9_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram109_run16 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram109_right : Option (Grid 11) := box36647_9_gram109_rightRows.map Grid.ofRows
private theorem box36647_9_gram109_right_eq : splitChild? row36647Orientation.signs box36647_9_gram109_run16 0 0 4 6 (-185942216481570) true = box36647_9_gram109_right := by decide +kernel

private def box36647_9_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram109_left.bind (run row36647Orientation.signs 8 0x7042407174514051502121707120715470838742804182a681a686a486946154827374928742))).map Grid.toRows)
private def box36647_9_gram110_run0 : Option (Grid 11) := box36647_9_gram110_run0Rows.map Grid.ofRows
private theorem box36647_9_gram110_run0_eq : (box36647_9_gram109_left.bind (run row36647Orientation.signs 8 0x7042407174514051502121707120715470838742804182a681a686a486946154827374928742)) = box36647_9_gram110_run0 := by decide +kernel

private def box36647_9_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram110_run0.bind (run row36647Orientation.signs 8 0x70424071745140515021217071207154708387428041))).map Grid.toRows)
private def box36647_9_gram110_run8 : Option (Grid 11) := box36647_9_gram110_run8Rows.map Grid.ofRows
private theorem box36647_9_gram110_run8_eq : (box36647_9_gram110_run0.bind (run row36647Orientation.signs 8 0x70424071745140515021217071207154708387428041)) = box36647_9_gram110_run8 := by decide +kernel

private def box36647_9_gram110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram110_run8.bind (run row36647Orientation.signs 3 0x704240717451))).map Grid.toRows)
private def box36647_9_gram110_run16 : Option (Grid 11) := box36647_9_gram110_run16Rows.map Grid.ofRows
private theorem box36647_9_gram110_run16_eq : (box36647_9_gram110_run8.bind (run row36647Orientation.signs 3 0x704240717451)) = box36647_9_gram110_run16 := by decide +kernel

private theorem box36647_9_gram110_run : box36647_9_gram109_left.bind (run row36647Orientation.signs 19 0x7042407174514051502121707120715470838742804182a681a686a486946154827374928742) = box36647_9_gram110_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x7042407174514051502121707120715470838742804182a681a686a486946154827374928742 box36647_9_gram110_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x70424071745140515021217071207154708387428041 box36647_9_gram110_run8_eq (box36647_9_gram110_run16_eq))

def box36647_9_gram110 : Tree 11 := .close 19 0x7042407174514051502121707120715470838742804182a681a686a486946154827374928742
private theorem box36647_9_gram110_checked : box36647_9_gram110.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram109_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram110_run (by decide +kernel)

private def box36647_9_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram109_right.bind (run row36647Orientation.signs 8 0x7280827087308720821082a980a9a098a9649864926492547254708380737492a0626052874290a1904180417021502182a681a6a46592654265a1657165216586a48194a96495649164765471546154827374928742))).map Grid.toRows)
private def box36647_9_gram111_run0 : Option (Grid 11) := box36647_9_gram111_run0Rows.map Grid.ofRows
private theorem box36647_9_gram111_run0_eq : (box36647_9_gram109_right.bind (run row36647Orientation.signs 8 0x7280827087308720821082a980a9a098a9649864926492547254708380737492a0626052874290a1904180417021502182a681a6a46592654265a1657165216586a48194a96495649164765471546154827374928742)) = box36647_9_gram111_run0 := by decide +kernel

private def box36647_9_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram111_run0.bind (run row36647Orientation.signs 8 0x7280827087308720821082a980a9a098a9649864926492547254708380737492a0626052874290a1904180417021502182a681a6a46592654265a1657165216586a48194a964))).map Grid.toRows)
private def box36647_9_gram111_run8 : Option (Grid 11) := box36647_9_gram111_run8Rows.map Grid.ofRows
private theorem box36647_9_gram111_run8_eq : (box36647_9_gram111_run0.bind (run row36647Orientation.signs 8 0x7280827087308720821082a980a9a098a9649864926492547254708380737492a0626052874290a1904180417021502182a681a6a46592654265a1657165216586a48194a964)) = box36647_9_gram111_run8 := by decide +kernel

private def box36647_9_gram111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram111_run8.bind (run row36647Orientation.signs 8 0x7280827087308720821082a980a9a098a9649864926492547254708380737492a0626052874290a1904180417021502182a681a6a465))).map Grid.toRows)
private def box36647_9_gram111_run16 : Option (Grid 11) := box36647_9_gram111_run16Rows.map Grid.ofRows
private theorem box36647_9_gram111_run16_eq : (box36647_9_gram111_run8.bind (run row36647Orientation.signs 8 0x7280827087308720821082a980a9a098a9649864926492547254708380737492a0626052874290a1904180417021502182a681a6a465)) = box36647_9_gram111_run16 := by decide +kernel

private def box36647_9_gram111_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram111_run16.bind (run row36647Orientation.signs 8 0x7280827087308720821082a980a9a098a9649864926492547254708380737492a06260528742))).map Grid.toRows)
private def box36647_9_gram111_run24 : Option (Grid 11) := box36647_9_gram111_run24Rows.map Grid.ofRows
private theorem box36647_9_gram111_run24_eq : (box36647_9_gram111_run16.bind (run row36647Orientation.signs 8 0x7280827087308720821082a980a9a098a9649864926492547254708380737492a06260528742)) = box36647_9_gram111_run24 := by decide +kernel

private def box36647_9_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram111_run24.bind (run row36647Orientation.signs 8 0x7280827087308720821082a980a9a098a96498649264))).map Grid.toRows)
private def box36647_9_gram111_run32 : Option (Grid 11) := box36647_9_gram111_run32Rows.map Grid.ofRows
private theorem box36647_9_gram111_run32_eq : (box36647_9_gram111_run24.bind (run row36647Orientation.signs 8 0x7280827087308720821082a980a9a098a96498649264)) = box36647_9_gram111_run32 := by decide +kernel

private def box36647_9_gram111_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram111_run32.bind (run row36647Orientation.signs 3 0x728082708730))).map Grid.toRows)
private def box36647_9_gram111_run40 : Option (Grid 11) := box36647_9_gram111_run40Rows.map Grid.ofRows
private theorem box36647_9_gram111_run40_eq : (box36647_9_gram111_run32.bind (run row36647Orientation.signs 3 0x728082708730)) = box36647_9_gram111_run40 := by decide +kernel

private theorem box36647_9_gram111_run : box36647_9_gram109_right.bind (run row36647Orientation.signs 43 0x7280827087308720821082a980a9a098a9649864926492547254708380737492a0626052874290a1904180417021502182a681a6a46592654265a1657165216586a48194a96495649164765471546154827374928742) = box36647_9_gram111_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x7280827087308720821082a980a9a098a9649864926492547254708380737492a0626052874290a1904180417021502182a681a6a46592654265a1657165216586a48194a96495649164765471546154827374928742 box36647_9_gram111_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x7280827087308720821082a980a9a098a9649864926492547254708380737492a0626052874290a1904180417021502182a681a6a46592654265a1657165216586a48194a964 box36647_9_gram111_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x7280827087308720821082a980a9a098a9649864926492547254708380737492a0626052874290a1904180417021502182a681a6a465 box36647_9_gram111_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x7280827087308720821082a980a9a098a9649864926492547254708380737492a06260528742 box36647_9_gram111_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x7280827087308720821082a980a9a098a96498649264 box36647_9_gram111_run32_eq (box36647_9_gram111_run40_eq)))))

def box36647_9_gram111 : Tree 11 := .close 43 0x7280827087308720821082a980a9a098a9649864926492547254708380737492a0626052874290a1904180417021502182a681a6a46592654265a1657165216586a48194a96495649164765471546154827374928742
private theorem box36647_9_gram111_checked : box36647_9_gram111.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram109_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram111_run (by decide +kernel)

def box36647_9_gram109 : Tree 11 := .split 22 0x7254827374928742725474927254749282a686a49254a062605240515021a465a26542652165956461546152 4 6 (-185942216481570) box36647_9_gram110 box36647_9_gram111
private theorem box36647_9_gram109_checked : box36647_9_gram109.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram108_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram109_run box36647_9_gram109_left_eq box36647_9_gram109_right_eq box36647_9_gram110_checked box36647_9_gram111_checked

private def box36647_9_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram108_right.bind (run row36647Orientation.signs 8 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a572547083827374928742854280417021712085a682a681a686a5725471547083827374928742854270217120725471547083827374928742702172547154827374928742725482737492874272548273749287427254749272547492a06260525061804185a682a681a686a492546052405240515021a465a2654265216561546152))).map Grid.toRows)
private def box36647_9_gram112_run0 : Option (Grid 11) := box36647_9_gram112_run0Rows.map Grid.ofRows
private theorem box36647_9_gram112_run0_eq : (box36647_9_gram108_right.bind (run row36647Orientation.signs 8 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a572547083827374928742854280417021712085a682a681a686a5725471547083827374928742854270217120725471547083827374928742702172547154827374928742725482737492874272548273749287427254749272547492a06260525061804185a682a681a686a492546052405240515021a465a2654265216561546152)) = box36647_9_gram112_run0 := by decide +kernel

private def box36647_9_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram112_run0.bind (run row36647Orientation.signs 8 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a572547083827374928742854280417021712085a682a681a686a5725471547083827374928742854270217120725471547083827374928742702172547154827374928742725482737492874272548273749287427254749272547492a06260525061804185a682a681a686a4925460524052))).map Grid.toRows)
private def box36647_9_gram112_run8 : Option (Grid 11) := box36647_9_gram112_run8Rows.map Grid.ofRows
private theorem box36647_9_gram112_run8_eq : (box36647_9_gram112_run0.bind (run row36647Orientation.signs 8 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a572547083827374928742854280417021712085a682a681a686a5725471547083827374928742854270217120725471547083827374928742702172547154827374928742725482737492874272548273749287427254749272547492a06260525061804185a682a681a686a4925460524052)) = box36647_9_gram112_run8 := by decide +kernel

private def box36647_9_gram112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram112_run8.bind (run row36647Orientation.signs 8 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a572547083827374928742854280417021712085a682a681a686a5725471547083827374928742854270217120725471547083827374928742702172547154827374928742725482737492874272548273749287427254749272547492a06260525061))).map Grid.toRows)
private def box36647_9_gram112_run16 : Option (Grid 11) := box36647_9_gram112_run16Rows.map Grid.ofRows
private theorem box36647_9_gram112_run16_eq : (box36647_9_gram112_run8.bind (run row36647Orientation.signs 8 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a572547083827374928742854280417021712085a682a681a686a5725471547083827374928742854270217120725471547083827374928742702172547154827374928742725482737492874272548273749287427254749272547492a06260525061)) = box36647_9_gram112_run16 := by decide +kernel

private def box36647_9_gram112_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram112_run16.bind (run row36647Orientation.signs 8 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a572547083827374928742854280417021712085a682a681a686a57254715470838273749287428542702171207254715470838273749287427021725471548273749287427254827374928742725482737492))).map Grid.toRows)
private def box36647_9_gram112_run24 : Option (Grid 11) := box36647_9_gram112_run24Rows.map Grid.ofRows
private theorem box36647_9_gram112_run24_eq : (box36647_9_gram112_run16.bind (run row36647Orientation.signs 8 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a572547083827374928742854280417021712085a682a681a686a57254715470838273749287428542702171207254715470838273749287427021725471548273749287427254827374928742725482737492)) = box36647_9_gram112_run24 := by decide +kernel

private def box36647_9_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram112_run24.bind (run row36647Orientation.signs 8 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a572547083827374928742854280417021712085a682a681a686a572547154708382737492874285427021712072547154708382737492874270217254715482737492))).map Grid.toRows)
private def box36647_9_gram112_run32 : Option (Grid 11) := box36647_9_gram112_run32Rows.map Grid.ofRows
private theorem box36647_9_gram112_run32_eq : (box36647_9_gram112_run24.bind (run row36647Orientation.signs 8 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a572547083827374928742854280417021712085a682a681a686a572547154708382737492874285427021712072547154708382737492874270217254715482737492)) = box36647_9_gram112_run32 := by decide +kernel

private def box36647_9_gram112_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram112_run32.bind (run row36647Orientation.signs 8 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a572547083827374928742854280417021712085a682a681a686a5725471547083827374928742854270217120725471547083))).map Grid.toRows)
private def box36647_9_gram112_run40 : Option (Grid 11) := box36647_9_gram112_run40Rows.map Grid.ofRows
private theorem box36647_9_gram112_run40_eq : (box36647_9_gram112_run32.bind (run row36647Orientation.signs 8 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a572547083827374928742854280417021712085a682a681a686a5725471547083827374928742854270217120725471547083)) = box36647_9_gram112_run40 := by decide +kernel

private def box36647_9_gram112_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram112_run40.bind (run row36647Orientation.signs 8 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a572547083827374928742854280417021712085a682a681a686a57254715470838273))).map Grid.toRows)
private def box36647_9_gram112_run48 : Option (Grid 11) := box36647_9_gram112_run48Rows.map Grid.ofRows
private theorem box36647_9_gram112_run48_eq : (box36647_9_gram112_run40.bind (run row36647Orientation.signs 8 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a572547083827374928742854280417021712085a682a681a686a57254715470838273)) = box36647_9_gram112_run48 := by decide +kernel

private def box36647_9_gram112_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram112_run48.bind (run row36647Orientation.signs 8 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a5725470838273749287428542804170217120))).map Grid.toRows)
private def box36647_9_gram112_run56 : Option (Grid 11) := box36647_9_gram112_run56Rows.map Grid.ofRows
private theorem box36647_9_gram112_run56_eq : (box36647_9_gram112_run48.bind (run row36647Orientation.signs 8 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a5725470838273749287428542804170217120)) = box36647_9_gram112_run56 := by decide +kernel

private def box36647_9_gram112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram112_run56.bind (run row36647Orientation.signs 8 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a57254))).map Grid.toRows)
private def box36647_9_gram112_run64 : Option (Grid 11) := box36647_9_gram112_run64Rows.map Grid.ofRows
private theorem box36647_9_gram112_run64_eq : (box36647_9_gram112_run56.bind (run row36647Orientation.signs 8 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a57254)) = box36647_9_gram112_run64 := by decide +kernel

private def box36647_9_gram112_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram112_run64.bind (run row36647Orientation.signs 8 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a5708382734072874285428041))).map Grid.toRows)
private def box36647_9_gram112_run72 : Option (Grid 11) := box36647_9_gram112_run72Rows.map Grid.ofRows
private theorem box36647_9_gram112_run72_eq : (box36647_9_gram112_run64.bind (run row36647Orientation.signs 8 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a5708382734072874285428041)) = box36647_9_gram112_run72 := by decide +kernel

private def box36647_9_gram112_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram112_run72.bind (run row36647Orientation.signs 8 0x85a682a681a686a5715470838273407287428542804170213270712085a682a6))).map Grid.toRows)
private def box36647_9_gram112_run80 : Option (Grid 11) := box36647_9_gram112_run80Rows.map Grid.ofRows
private theorem box36647_9_gram112_run80_eq : (box36647_9_gram112_run72.bind (run row36647Orientation.signs 8 0x85a682a681a686a5715470838273407287428542804170213270712085a682a6)) = box36647_9_gram112_run80 := by decide +kernel

private def box36647_9_gram112_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram112_run80.bind (run row36647Orientation.signs 8 0x85a682a681a686a57154708382734072))).map Grid.toRows)
private def box36647_9_gram112_run88 : Option (Grid 11) := box36647_9_gram112_run88Rows.map Grid.ofRows
private theorem box36647_9_gram112_run88_eq : (box36647_9_gram112_run80.bind (run row36647Orientation.signs 8 0x85a682a681a686a57154708382734072)) = box36647_9_gram112_run88 := by decide +kernel

private theorem box36647_9_gram112_run : box36647_9_gram108_right.bind (run row36647Orientation.signs 96 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a572547083827374928742854280417021712085a682a681a686a5725471547083827374928742854270217120725471547083827374928742702172547154827374928742725482737492874272548273749287427254749272547492a06260525061804185a682a681a686a492546052405240515021a465a2654265216561546152) = box36647_9_gram112_run88 :=
  run_from_eq row36647Orientation.signs 8 88 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a572547083827374928742854280417021712085a682a681a686a5725471547083827374928742854270217120725471547083827374928742702172547154827374928742725482737492874272548273749287427254749272547492a06260525061804185a682a681a686a492546052405240515021a465a2654265216561546152 box36647_9_gram112_run0_eq (run_from_eq row36647Orientation.signs 8 80 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a572547083827374928742854280417021712085a682a681a686a5725471547083827374928742854270217120725471547083827374928742702172547154827374928742725482737492874272548273749287427254749272547492a06260525061804185a682a681a686a4925460524052 box36647_9_gram112_run8_eq (run_from_eq row36647Orientation.signs 8 72 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a572547083827374928742854280417021712085a682a681a686a5725471547083827374928742854270217120725471547083827374928742702172547154827374928742725482737492874272548273749287427254749272547492a06260525061 box36647_9_gram112_run16_eq (run_from_eq row36647Orientation.signs 8 64 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a572547083827374928742854280417021712085a682a681a686a57254715470838273749287428542702171207254715470838273749287427021725471548273749287427254827374928742725482737492 box36647_9_gram112_run24_eq (run_from_eq row36647Orientation.signs 8 56 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a572547083827374928742854280417021712085a682a681a686a572547154708382737492874285427021712072547154708382737492874270217254715482737492 box36647_9_gram112_run32_eq (run_from_eq row36647Orientation.signs 8 48 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a572547083827374928742854280417021712085a682a681a686a5725471547083827374928742854270217120725471547083 box36647_9_gram112_run40_eq (run_from_eq row36647Orientation.signs 8 40 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a572547083827374928742854280417021712085a682a681a686a57254715470838273 box36647_9_gram112_run48_eq (run_from_eq row36647Orientation.signs 8 32 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a5725470838273749287428542804170217120 box36647_9_gram112_run56_eq (run_from_eq row36647Orientation.signs 8 24 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a57254 box36647_9_gram112_run64_eq (run_from_eq row36647Orientation.signs 8 16 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a5708382734072874285428041 box36647_9_gram112_run72_eq (run_from_eq row36647Orientation.signs 8 8 0x85a682a681a686a5715470838273407287428542804170213270712085a682a6 box36647_9_gram112_run80_eq (box36647_9_gram112_run88_eq)))))))))))

private def box36647_9_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram112_run88 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram112_left : Option (Grid 11) := box36647_9_gram112_leftRows.map Grid.ofRows
private theorem box36647_9_gram112_left_eq : splitChild? row36647Orientation.signs box36647_9_gram112_run88 0 0 4 6 (-185942216481570) false = box36647_9_gram112_left := by decide +kernel

private def box36647_9_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram112_run88 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram112_right : Option (Grid 11) := box36647_9_gram112_rightRows.map Grid.ofRows
private theorem box36647_9_gram112_right_eq : splitChild? row36647Orientation.signs box36647_9_gram112_run88 0 0 4 6 (-185942216481570) true = box36647_9_gram112_right := by decide +kernel

private def box36647_9_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram112_left.bind (run row36647Orientation.signs 8 0x70547083508240824081745180418720712085a682a681a68694815461547083827380734072874285428041702132707120))).map Grid.toRows)
private def box36647_9_gram113_run0 : Option (Grid 11) := box36647_9_gram113_run0Rows.map Grid.ofRows
private theorem box36647_9_gram113_run0_eq : (box36647_9_gram112_left.bind (run row36647Orientation.signs 8 0x70547083508240824081745180418720712085a682a681a68694815461547083827380734072874285428041702132707120)) = box36647_9_gram113_run0 := by decide +kernel

private def box36647_9_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram113_run0.bind (run row36647Orientation.signs 8 0x70547083508240824081745180418720712085a682a681a686948154615470838273))).map Grid.toRows)
private def box36647_9_gram113_run8 : Option (Grid 11) := box36647_9_gram113_run8Rows.map Grid.ofRows
private theorem box36647_9_gram113_run8_eq : (box36647_9_gram113_run0.bind (run row36647Orientation.signs 8 0x70547083508240824081745180418720712085a682a681a686948154615470838273)) = box36647_9_gram113_run8 := by decide +kernel

private def box36647_9_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram113_run8.bind (run row36647Orientation.signs 8 0x705470835082408240817451804187207120))).map Grid.toRows)
private def box36647_9_gram113_run16 : Option (Grid 11) := box36647_9_gram113_run16Rows.map Grid.ofRows
private theorem box36647_9_gram113_run16_eq : (box36647_9_gram113_run8.bind (run row36647Orientation.signs 8 0x705470835082408240817451804187207120)) = box36647_9_gram113_run16 := by decide +kernel

private def box36647_9_gram113_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram113_run16.bind (run row36647Orientation.signs 1 0x7054))).map Grid.toRows)
private def box36647_9_gram113_run24 : Option (Grid 11) := box36647_9_gram113_run24Rows.map Grid.ofRows
private theorem box36647_9_gram113_run24_eq : (box36647_9_gram113_run16.bind (run row36647Orientation.signs 1 0x7054)) = box36647_9_gram113_run24 := by decide +kernel

private theorem box36647_9_gram113_run : box36647_9_gram112_left.bind (run row36647Orientation.signs 25 0x70547083508240824081745180418720712085a682a681a68694815461547083827380734072874285428041702132707120) = box36647_9_gram113_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x70547083508240824081745180418720712085a682a681a68694815461547083827380734072874285428041702132707120 box36647_9_gram113_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x70547083508240824081745180418720712085a682a681a686948154615470838273 box36647_9_gram113_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x705470835082408240817451804187207120 box36647_9_gram113_run16_eq (box36647_9_gram113_run24_eq)))

def box36647_9_gram113 : Tree 11 := .close 25 0x70547083508240824081745180418720712085a682a681a68694815461547083827380734072874285428041702132707120
private theorem box36647_9_gram113_checked : box36647_9_gram113.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram112_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram113_run (by decide +kernel)

private def box36647_9_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram112_right.bind (run row36647Orientation.signs 8 0x8073874280427042408174514051804150217120821080a982a681a686a54265a16521658194a964986491646154708380739072874285429041804170217120))).map Grid.toRows)
private def box36647_9_gram114_run0 : Option (Grid 11) := box36647_9_gram114_run0Rows.map Grid.ofRows
private theorem box36647_9_gram114_run0_eq : (box36647_9_gram112_right.bind (run row36647Orientation.signs 8 0x8073874280427042408174514051804150217120821080a982a681a686a54265a16521658194a964986491646154708380739072874285429041804170217120)) = box36647_9_gram114_run0 := by decide +kernel

private def box36647_9_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram114_run0.bind (run row36647Orientation.signs 8 0x8073874280427042408174514051804150217120821080a982a681a686a54265a16521658194a9649864916461547083))).map Grid.toRows)
private def box36647_9_gram114_run8 : Option (Grid 11) := box36647_9_gram114_run8Rows.map Grid.ofRows
private theorem box36647_9_gram114_run8_eq : (box36647_9_gram114_run0.bind (run row36647Orientation.signs 8 0x8073874280427042408174514051804150217120821080a982a681a686a54265a16521658194a9649864916461547083)) = box36647_9_gram114_run8 := by decide +kernel

private def box36647_9_gram114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram114_run8.bind (run row36647Orientation.signs 8 0x8073874280427042408174514051804150217120821080a982a681a686a54265))).map Grid.toRows)
private def box36647_9_gram114_run16 : Option (Grid 11) := box36647_9_gram114_run16Rows.map Grid.ofRows
private theorem box36647_9_gram114_run16_eq : (box36647_9_gram114_run8.bind (run row36647Orientation.signs 8 0x8073874280427042408174514051804150217120821080a982a681a686a54265)) = box36647_9_gram114_run16 := by decide +kernel

private def box36647_9_gram114_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram114_run16.bind (run row36647Orientation.signs 8 0x80738742804270424081745140518041))).map Grid.toRows)
private def box36647_9_gram114_run24 : Option (Grid 11) := box36647_9_gram114_run24Rows.map Grid.ofRows
private theorem box36647_9_gram114_run24_eq : (box36647_9_gram114_run16.bind (run row36647Orientation.signs 8 0x80738742804270424081745140518041)) = box36647_9_gram114_run24 := by decide +kernel

private theorem box36647_9_gram114_run : box36647_9_gram112_right.bind (run row36647Orientation.signs 32 0x8073874280427042408174514051804150217120821080a982a681a686a54265a16521658194a964986491646154708380739072874285429041804170217120) = box36647_9_gram114_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x8073874280427042408174514051804150217120821080a982a681a686a54265a16521658194a964986491646154708380739072874285429041804170217120 box36647_9_gram114_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x8073874280427042408174514051804150217120821080a982a681a686a54265a16521658194a9649864916461547083 box36647_9_gram114_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x8073874280427042408174514051804150217120821080a982a681a686a54265 box36647_9_gram114_run16_eq (box36647_9_gram114_run24_eq)))

def box36647_9_gram114 : Tree 11 := .close 32 0x8073874280427042408174514051804150217120821080a982a681a686a54265a16521658194a964986491646154708380739072874285429041804170217120
private theorem box36647_9_gram114_checked : box36647_9_gram114.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram112_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram114_run (by decide +kernel)

def box36647_9_gram112 : Tree 11 := .split 96 0x85a682a681a686a5715470838273407287428542804170213270712085a682a681a686a570838273407287428542804170213270712085a682a681a686a572547083827374928742854280417021712085a682a681a686a5725471547083827374928742854270217120725471547083827374928742702172547154827374928742725482737492874272548273749287427254749272547492a06260525061804185a682a681a686a492546052405240515021a465a2654265216561546152 4 6 (-185942216481570) box36647_9_gram113 box36647_9_gram114
private theorem box36647_9_gram112_checked : box36647_9_gram112.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram108_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram112_run box36647_9_gram112_left_eq box36647_9_gram112_right_eq box36647_9_gram113_checked box36647_9_gram114_checked

def box36647_9_gram108 : Tree 11 := .split 4 0x9154749595644251 5 6 (60200535394214) box36647_9_gram109 box36647_9_gram112
private theorem box36647_9_gram108_checked : box36647_9_gram108.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram107_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram108_run box36647_9_gram108_left_eq box36647_9_gram108_right_eq box36647_9_gram109_checked box36647_9_gram112_checked

private def box36647_9_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram107_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_9_gram115_run0 : Option (Grid 11) := box36647_9_gram115_run0Rows.map Grid.ofRows
private theorem box36647_9_gram115_run0_eq : (box36647_9_gram107_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_9_gram115_run0 := by decide +kernel

private theorem box36647_9_gram115_run : box36647_9_gram107_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_9_gram115_run0 :=
  box36647_9_gram115_run0_eq

private def box36647_9_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram115_run0 0 0 5 6 (60200535394214) false).map Grid.toRows)
private def box36647_9_gram115_left : Option (Grid 11) := box36647_9_gram115_leftRows.map Grid.ofRows
private theorem box36647_9_gram115_left_eq : splitChild? row36647Orientation.signs box36647_9_gram115_run0 0 0 5 6 (60200535394214) false = box36647_9_gram115_left := by decide +kernel

private def box36647_9_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram115_run0 0 0 5 6 (60200535394214) true).map Grid.toRows)
private def box36647_9_gram115_right : Option (Grid 11) := box36647_9_gram115_rightRows.map Grid.ofRows
private theorem box36647_9_gram115_right_eq : splitChild? row36647Orientation.signs box36647_9_gram115_run0 0 0 5 6 (60200535394214) true = box36647_9_gram115_right := by decide +kernel

private def box36647_9_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram115_left.bind (run row36647Orientation.signs 8 0x725482738742702182737492874272547154749272547492405182a686a492549154a05250217495a465a26542652165956461546152))).map Grid.toRows)
private def box36647_9_gram116_run0 : Option (Grid 11) := box36647_9_gram116_run0Rows.map Grid.ofRows
private theorem box36647_9_gram116_run0_eq : (box36647_9_gram115_left.bind (run row36647Orientation.signs 8 0x725482738742702182737492874272547154749272547492405182a686a492549154a05250217495a465a26542652165956461546152)) = box36647_9_gram116_run0 := by decide +kernel

private def box36647_9_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram116_run0.bind (run row36647Orientation.signs 8 0x725482738742702182737492874272547154749272547492405182a686a492549154a0525021))).map Grid.toRows)
private def box36647_9_gram116_run8 : Option (Grid 11) := box36647_9_gram116_run8Rows.map Grid.ofRows
private theorem box36647_9_gram116_run8_eq : (box36647_9_gram116_run0.bind (run row36647Orientation.signs 8 0x725482738742702182737492874272547154749272547492405182a686a492549154a0525021)) = box36647_9_gram116_run8 := by decide +kernel

private def box36647_9_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram116_run8.bind (run row36647Orientation.signs 8 0x72548273874270218273749287427254715474927254))).map Grid.toRows)
private def box36647_9_gram116_run16 : Option (Grid 11) := box36647_9_gram116_run16Rows.map Grid.ofRows
private theorem box36647_9_gram116_run16_eq : (box36647_9_gram116_run8.bind (run row36647Orientation.signs 8 0x72548273874270218273749287427254715474927254)) = box36647_9_gram116_run16 := by decide +kernel

private def box36647_9_gram116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram116_run16.bind (run row36647Orientation.signs 3 0x725482738742))).map Grid.toRows)
private def box36647_9_gram116_run24 : Option (Grid 11) := box36647_9_gram116_run24Rows.map Grid.ofRows
private theorem box36647_9_gram116_run24_eq : (box36647_9_gram116_run16.bind (run row36647Orientation.signs 3 0x725482738742)) = box36647_9_gram116_run24 := by decide +kernel

private theorem box36647_9_gram116_run : box36647_9_gram115_left.bind (run row36647Orientation.signs 27 0x725482738742702182737492874272547154749272547492405182a686a492549154a05250217495a465a26542652165956461546152) = box36647_9_gram116_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x725482738742702182737492874272547154749272547492405182a686a492549154a05250217495a465a26542652165956461546152 box36647_9_gram116_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x725482738742702182737492874272547154749272547492405182a686a492549154a0525021 box36647_9_gram116_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x72548273874270218273749287427254715474927254 box36647_9_gram116_run16_eq (box36647_9_gram116_run24_eq)))

private def box36647_9_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram116_run24 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram116_left : Option (Grid 11) := box36647_9_gram116_leftRows.map Grid.ofRows
private theorem box36647_9_gram116_left_eq : splitChild? row36647Orientation.signs box36647_9_gram116_run24 0 0 4 6 (-185942216481570) false = box36647_9_gram116_left := by decide +kernel

private def box36647_9_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram116_run24 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram116_right : Option (Grid 11) := box36647_9_gram116_rightRows.map Grid.ofRows
private theorem box36647_9_gram116_right_eq : splitChild? row36647Orientation.signs box36647_9_gram116_run24 0 0 4 6 (-185942216481570) true = box36647_9_gram116_right := by decide +kernel

private def box36647_9_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram116_left.bind (run row36647Orientation.signs 8 0x9174915471547492745171209254708387428041702182a681a6216586a4869495647254715461548273749287423270))).map Grid.toRows)
private def box36647_9_gram117_run0 : Option (Grid 11) := box36647_9_gram117_run0Rows.map Grid.ofRows
private theorem box36647_9_gram117_run0_eq : (box36647_9_gram116_left.bind (run row36647Orientation.signs 8 0x9174915471547492745171209254708387428041702182a681a6216586a4869495647254715461548273749287423270)) = box36647_9_gram117_run0 := by decide +kernel

private def box36647_9_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram117_run0.bind (run row36647Orientation.signs 8 0x9174915471547492745171209254708387428041702182a681a6216586a48694))).map Grid.toRows)
private def box36647_9_gram117_run8 : Option (Grid 11) := box36647_9_gram117_run8Rows.map Grid.ofRows
private theorem box36647_9_gram117_run8_eq : (box36647_9_gram117_run0.bind (run row36647Orientation.signs 8 0x9174915471547492745171209254708387428041702182a681a6216586a48694)) = box36647_9_gram117_run8 := by decide +kernel

private def box36647_9_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram117_run8.bind (run row36647Orientation.signs 8 0x91749154715474927451712092547083))).map Grid.toRows)
private def box36647_9_gram117_run16 : Option (Grid 11) := box36647_9_gram117_run16Rows.map Grid.ofRows
private theorem box36647_9_gram117_run16_eq : (box36647_9_gram117_run8.bind (run row36647Orientation.signs 8 0x91749154715474927451712092547083)) = box36647_9_gram117_run16 := by decide +kernel

private theorem box36647_9_gram117_run : box36647_9_gram116_left.bind (run row36647Orientation.signs 24 0x9174915471547492745171209254708387428041702182a681a6216586a4869495647254715461548273749287423270) = box36647_9_gram117_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x9174915471547492745171209254708387428041702182a681a6216586a4869495647254715461548273749287423270 box36647_9_gram117_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x9174915471547492745171209254708387428041702182a681a6216586a48694 box36647_9_gram117_run8_eq (box36647_9_gram117_run16_eq))

def box36647_9_gram117 : Tree 11 := .close 24 0x9174915471547492745171209254708387428041702182a681a6216586a4869495647254715461548273749287423270
private theorem box36647_9_gram117_checked : box36647_9_gram117.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram116_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram117_run (by decide +kernel)

private def box36647_9_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram116_right.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a96498648073a0626052874290a190418041a0217021502182a981a6a46592654265a1657165216586a4a9649864956491647654715461547492))).map Grid.toRows)
private def box36647_9_gram118_run0 : Option (Grid 11) := box36647_9_gram118_run0Rows.map Grid.ofRows
private theorem box36647_9_gram118_run0_eq : (box36647_9_gram116_right.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a96498648073a0626052874290a190418041a0217021502182a981a6a46592654265a1657165216586a4a9649864956491647654715461547492)) = box36647_9_gram118_run0 := by decide +kernel

private def box36647_9_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram118_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a96498648073a0626052874290a190418041a0217021502182a981a6a46592654265a1657165216586a4))).map Grid.toRows)
private def box36647_9_gram118_run8 : Option (Grid 11) := box36647_9_gram118_run8Rows.map Grid.ofRows
private theorem box36647_9_gram118_run8_eq : (box36647_9_gram118_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a96498648073a0626052874290a190418041a0217021502182a981a6a46592654265a1657165216586a4)) = box36647_9_gram118_run8 := by decide +kernel

private def box36647_9_gram118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram118_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a96498648073a0626052874290a190418041a0217021502182a9))).map Grid.toRows)
private def box36647_9_gram118_run16 : Option (Grid 11) := box36647_9_gram118_run16Rows.map Grid.ofRows
private theorem box36647_9_gram118_run16_eq : (box36647_9_gram118_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a96498648073a0626052874290a190418041a0217021502182a9)) = box36647_9_gram118_run16 := by decide +kernel

private def box36647_9_gram118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram118_run16.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a96498648073a0626052))).map Grid.toRows)
private def box36647_9_gram118_run24 : Option (Grid 11) := box36647_9_gram118_run24Rows.map Grid.ofRows
private theorem box36647_9_gram118_run24_eq : (box36647_9_gram118_run16.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a96498648073a0626052)) = box36647_9_gram118_run24 := by decide +kernel

private def box36647_9_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram118_run24.bind (run row36647Orientation.signs 1 0x40a9))).map Grid.toRows)
private def box36647_9_gram118_run32 : Option (Grid 11) := box36647_9_gram118_run32Rows.map Grid.ofRows
private theorem box36647_9_gram118_run32_eq : (box36647_9_gram118_run24.bind (run row36647Orientation.signs 1 0x40a9)) = box36647_9_gram118_run32 := by decide +kernel

private theorem box36647_9_gram118_run : box36647_9_gram116_right.bind (run row36647Orientation.signs 33 0x40a990a840a8a098a96498648073a0626052874290a190418041a0217021502182a981a6a46592654265a1657165216586a4a9649864956491647654715461547492) = box36647_9_gram118_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x40a990a840a8a098a96498648073a0626052874290a190418041a0217021502182a981a6a46592654265a1657165216586a4a9649864956491647654715461547492 box36647_9_gram118_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x40a990a840a8a098a96498648073a0626052874290a190418041a0217021502182a981a6a46592654265a1657165216586a4 box36647_9_gram118_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x40a990a840a8a098a96498648073a0626052874290a190418041a0217021502182a9 box36647_9_gram118_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x40a990a840a8a098a96498648073a0626052 box36647_9_gram118_run24_eq (box36647_9_gram118_run32_eq))))

def box36647_9_gram118 : Tree 11 := .close 33 0x40a990a840a8a098a96498648073a0626052874290a190418041a0217021502182a981a6a46592654265a1657165216586a4a9649864956491647654715461547492
private theorem box36647_9_gram118_checked : box36647_9_gram118.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram116_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram118_run (by decide +kernel)

def box36647_9_gram116 : Tree 11 := .split 27 0x725482738742702182737492874272547154749272547492405182a686a492549154a05250217495a465a26542652165956461546152 4 6 (-185942216481570) box36647_9_gram117 box36647_9_gram118
private theorem box36647_9_gram116_checked : box36647_9_gram116.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram115_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram116_run box36647_9_gram116_left_eq box36647_9_gram116_right_eq box36647_9_gram117_checked box36647_9_gram118_checked

private def box36647_9_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram115_right.bind (run row36647Orientation.signs 3 0xa26542656152))).map Grid.toRows)
private def box36647_9_gram119_run0 : Option (Grid 11) := box36647_9_gram119_run0Rows.map Grid.ofRows
private theorem box36647_9_gram119_run0_eq : (box36647_9_gram115_right.bind (run row36647Orientation.signs 3 0xa26542656152)) = box36647_9_gram119_run0 := by decide +kernel

private theorem box36647_9_gram119_run : box36647_9_gram115_right.bind (run row36647Orientation.signs 3 0xa26542656152) = box36647_9_gram119_run0 :=
  box36647_9_gram119_run0_eq

private def box36647_9_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram119_run0 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram119_left : Option (Grid 11) := box36647_9_gram119_leftRows.map Grid.ofRows
private theorem box36647_9_gram119_left_eq : splitChild? row36647Orientation.signs box36647_9_gram119_run0 0 0 4 6 (-185942216481570) false = box36647_9_gram119_left := by decide +kernel

private def box36647_9_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram119_run0 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram119_right : Option (Grid 11) := box36647_9_gram119_rightRows.map Grid.ofRows
private theorem box36647_9_gram119_right_eq : splitChild? row36647Orientation.signs box36647_9_gram119_run0 0 0 4 6 (-185942216481570) true = box36647_9_gram119_right := by decide +kernel

private def box36647_9_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram119_left.bind (run row36647Orientation.signs 8 0x94659574749274517120725470547083749287424051804182a681a686a4925472545042405150217495a465a1652165869495646154))).map Grid.toRows)
private def box36647_9_gram120_run0 : Option (Grid 11) := box36647_9_gram120_run0Rows.map Grid.ofRows
private theorem box36647_9_gram120_run0_eq : (box36647_9_gram119_left.bind (run row36647Orientation.signs 8 0x94659574749274517120725470547083749287424051804182a681a686a4925472545042405150217495a465a1652165869495646154)) = box36647_9_gram120_run0 := by decide +kernel

private def box36647_9_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram120_run0.bind (run row36647Orientation.signs 8 0x94659574749274517120725470547083749287424051804182a681a686a49254725450424051))).map Grid.toRows)
private def box36647_9_gram120_run8 : Option (Grid 11) := box36647_9_gram120_run8Rows.map Grid.ofRows
private theorem box36647_9_gram120_run8_eq : (box36647_9_gram120_run0.bind (run row36647Orientation.signs 8 0x94659574749274517120725470547083749287424051804182a681a686a49254725450424051)) = box36647_9_gram120_run8 := by decide +kernel

private def box36647_9_gram120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram120_run8.bind (run row36647Orientation.signs 8 0x94659574749274517120725470547083749287424051))).map Grid.toRows)
private def box36647_9_gram120_run16 : Option (Grid 11) := box36647_9_gram120_run16Rows.map Grid.ofRows
private theorem box36647_9_gram120_run16_eq : (box36647_9_gram120_run8.bind (run row36647Orientation.signs 8 0x94659574749274517120725470547083749287424051)) = box36647_9_gram120_run16 := by decide +kernel

private def box36647_9_gram120_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram120_run16.bind (run row36647Orientation.signs 3 0x946595747492))).map Grid.toRows)
private def box36647_9_gram120_run24 : Option (Grid 11) := box36647_9_gram120_run24Rows.map Grid.ofRows
private theorem box36647_9_gram120_run24_eq : (box36647_9_gram120_run16.bind (run row36647Orientation.signs 3 0x946595747492)) = box36647_9_gram120_run24 := by decide +kernel

private theorem box36647_9_gram120_run : box36647_9_gram119_left.bind (run row36647Orientation.signs 27 0x94659574749274517120725470547083749287424051804182a681a686a4925472545042405150217495a465a1652165869495646154) = box36647_9_gram120_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x94659574749274517120725470547083749287424051804182a681a686a4925472545042405150217495a465a1652165869495646154 box36647_9_gram120_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x94659574749274517120725470547083749287424051804182a681a686a49254725450424051 box36647_9_gram120_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x94659574749274517120725470547083749287424051 box36647_9_gram120_run16_eq (box36647_9_gram120_run24_eq)))

def box36647_9_gram120 : Tree 11 := .close 27 0x94659574749274517120725470547083749287424051804182a681a686a4925472545042405150217495a465a1652165869495646154
private theorem box36647_9_gram120_checked : box36647_9_gram120.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram119_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram120_run (by decide +kernel)

private def box36647_9_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram119_right.bind (run row36647Orientation.signs 3 0x654161526541))).map Grid.toRows)
private def box36647_9_gram121_run0 : Option (Grid 11) := box36647_9_gram121_run0Rows.map Grid.ofRows
private theorem box36647_9_gram121_run0_eq : (box36647_9_gram119_right.bind (run row36647Orientation.signs 3 0x654161526541)) = box36647_9_gram121_run0 := by decide +kernel

private theorem box36647_9_gram121_run : box36647_9_gram119_right.bind (run row36647Orientation.signs 3 0x654161526541) = box36647_9_gram121_run0 :=
  box36647_9_gram121_run0_eq

def box36647_9_gram121 : Tree 11 := .close 3 0x654161526541
private theorem box36647_9_gram121_checked : box36647_9_gram121.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram119_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram121_run (by decide +kernel)

def box36647_9_gram119 : Tree 11 := .split 3 0xa26542656152 4 6 (-185942216481570) box36647_9_gram120 box36647_9_gram121
private theorem box36647_9_gram119_checked : box36647_9_gram119.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram115_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram119_run box36647_9_gram119_left_eq box36647_9_gram119_right_eq box36647_9_gram120_checked box36647_9_gram121_checked

def box36647_9_gram115 : Tree 11 := .split 1 0x4251 5 6 (60200535394214) box36647_9_gram116 box36647_9_gram119
private theorem box36647_9_gram115_checked : box36647_9_gram115.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram107_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram115_run box36647_9_gram115_left_eq box36647_9_gram115_right_eq box36647_9_gram116_checked box36647_9_gram119_checked

def box36647_9_gram107 : Tree 11 := .split 14 0x3210312032103120321031203210312032103120a496216586946154 4 5 (60200535394214) box36647_9_gram108 box36647_9_gram115
private theorem box36647_9_gram107_checked : box36647_9_gram107.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram106_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram107_run box36647_9_gram107_left_eq box36647_9_gram107_right_eq box36647_9_gram108_checked box36647_9_gram115_checked

private def box36647_9_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram106_right.bind (run row36647Orientation.signs 8 0x86a49254a462a4529541426591649154615242515021216595646154))).map Grid.toRows)
private def box36647_9_gram122_run0 : Option (Grid 11) := box36647_9_gram122_run0Rows.map Grid.ofRows
private theorem box36647_9_gram122_run0_eq : (box36647_9_gram106_right.bind (run row36647Orientation.signs 8 0x86a49254a462a4529541426591649154615242515021216595646154)) = box36647_9_gram122_run0 := by decide +kernel

private def box36647_9_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram122_run0.bind (run row36647Orientation.signs 6 0x86a49254a462a45295414265))).map Grid.toRows)
private def box36647_9_gram122_run8 : Option (Grid 11) := box36647_9_gram122_run8Rows.map Grid.ofRows
private theorem box36647_9_gram122_run8_eq : (box36647_9_gram122_run0.bind (run row36647Orientation.signs 6 0x86a49254a462a45295414265)) = box36647_9_gram122_run8 := by decide +kernel

private theorem box36647_9_gram122_run : box36647_9_gram106_right.bind (run row36647Orientation.signs 14 0x86a49254a462a4529541426591649154615242515021216595646154) = box36647_9_gram122_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x86a49254a462a4529541426591649154615242515021216595646154 box36647_9_gram122_run0_eq (box36647_9_gram122_run8_eq)

private def box36647_9_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram122_run8 0 0 4 5 (60200535394214) false).map Grid.toRows)
private def box36647_9_gram122_left : Option (Grid 11) := box36647_9_gram122_leftRows.map Grid.ofRows
private theorem box36647_9_gram122_left_eq : splitChild? row36647Orientation.signs box36647_9_gram122_run8 0 0 4 5 (60200535394214) false = box36647_9_gram122_left := by decide +kernel

private def box36647_9_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram122_run8 0 0 4 5 (60200535394214) true).map Grid.toRows)
private def box36647_9_gram122_right : Option (Grid 11) := box36647_9_gram122_rightRows.map Grid.ofRows
private theorem box36647_9_gram122_right_eq : splitChild? row36647Orientation.signs box36647_9_gram122_run8 0 0 4 5 (60200535394214) true = box36647_9_gram122_right := by decide +kernel

private def box36647_9_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram122_left.bind (run row36647Orientation.signs 8 0x4075507470547083879274928092984240519041502182a982a6a26542652165a9649864926491647254915461547492a462a452645261529542654242514051))).map Grid.toRows)
private def box36647_9_gram123_run0 : Option (Grid 11) := box36647_9_gram123_run0Rows.map Grid.ofRows
private theorem box36647_9_gram123_run0_eq : (box36647_9_gram122_left.bind (run row36647Orientation.signs 8 0x4075507470547083879274928092984240519041502182a982a6a26542652165a9649864926491647254915461547492a462a452645261529542654242514051)) = box36647_9_gram123_run0 := by decide +kernel

private def box36647_9_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram123_run0.bind (run row36647Orientation.signs 8 0x4075507470547083879274928092984240519041502182a982a6a26542652165a9649864926491647254915461547492))).map Grid.toRows)
private def box36647_9_gram123_run8 : Option (Grid 11) := box36647_9_gram123_run8Rows.map Grid.ofRows
private theorem box36647_9_gram123_run8_eq : (box36647_9_gram123_run0.bind (run row36647Orientation.signs 8 0x4075507470547083879274928092984240519041502182a982a6a26542652165a9649864926491647254915461547492)) = box36647_9_gram123_run8 := by decide +kernel

private def box36647_9_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram123_run8.bind (run row36647Orientation.signs 8 0x4075507470547083879274928092984240519041502182a982a6a26542652165))).map Grid.toRows)
private def box36647_9_gram123_run16 : Option (Grid 11) := box36647_9_gram123_run16Rows.map Grid.ofRows
private theorem box36647_9_gram123_run16_eq : (box36647_9_gram123_run8.bind (run row36647Orientation.signs 8 0x4075507470547083879274928092984240519041502182a982a6a26542652165)) = box36647_9_gram123_run16 := by decide +kernel

private def box36647_9_gram123_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram123_run16.bind (run row36647Orientation.signs 8 0x40755074705470838792749280929842))).map Grid.toRows)
private def box36647_9_gram123_run24 : Option (Grid 11) := box36647_9_gram123_run24Rows.map Grid.ofRows
private theorem box36647_9_gram123_run24_eq : (box36647_9_gram123_run16.bind (run row36647Orientation.signs 8 0x40755074705470838792749280929842)) = box36647_9_gram123_run24 := by decide +kernel

private theorem box36647_9_gram123_run : box36647_9_gram122_left.bind (run row36647Orientation.signs 32 0x4075507470547083879274928092984240519041502182a982a6a26542652165a9649864926491647254915461547492a462a452645261529542654242514051) = box36647_9_gram123_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x4075507470547083879274928092984240519041502182a982a6a26542652165a9649864926491647254915461547492a462a452645261529542654242514051 box36647_9_gram123_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x4075507470547083879274928092984240519041502182a982a6a26542652165a9649864926491647254915461547492 box36647_9_gram123_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x4075507470547083879274928092984240519041502182a982a6a26542652165 box36647_9_gram123_run16_eq (box36647_9_gram123_run24_eq)))

def box36647_9_gram123 : Tree 11 := .close 32 0x4075507470547083879274928092984240519041502182a982a6a26542652165a9649864926491647254915461547492a462a452645261529542654242514051
private theorem box36647_9_gram123_checked : box36647_9_gram123.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram122_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram123_run (by decide +kernel)

private def box36647_9_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram122_right.bind (run row36647Orientation.signs 2 0x54624251))).map Grid.toRows)
private def box36647_9_gram124_run0 : Option (Grid 11) := box36647_9_gram124_run0Rows.map Grid.ofRows
private theorem box36647_9_gram124_run0_eq : (box36647_9_gram122_right.bind (run row36647Orientation.signs 2 0x54624251)) = box36647_9_gram124_run0 := by decide +kernel

private theorem box36647_9_gram124_run : box36647_9_gram122_right.bind (run row36647Orientation.signs 2 0x54624251) = box36647_9_gram124_run0 :=
  box36647_9_gram124_run0_eq

def box36647_9_gram124 : Tree 11 := .close 2 0x54624251
private theorem box36647_9_gram124_checked : box36647_9_gram124.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram122_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram124_run (by decide +kernel)

def box36647_9_gram122 : Tree 11 := .split 14 0x86a49254a462a4529541426591649154615242515021216595646154 4 5 (60200535394214) box36647_9_gram123 box36647_9_gram124
private theorem box36647_9_gram122_checked : box36647_9_gram122.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram106_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram122_run box36647_9_gram122_left_eq box36647_9_gram122_right_eq box36647_9_gram123_checked box36647_9_gram124_checked

def box36647_9_gram106 : Tree 11 := .split 10 0x615221a6615221a6615221a661949154a2659564 4 6 (-173368048372835) box36647_9_gram107 box36647_9_gram122
private theorem box36647_9_gram106_checked : box36647_9_gram106.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram105_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram106_run box36647_9_gram106_left_eq box36647_9_gram106_right_eq box36647_9_gram107_checked box36647_9_gram122_checked

private def box36647_9_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram105_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_9_gram125_run0 : Option (Grid 11) := box36647_9_gram125_run0Rows.map Grid.ofRows
private theorem box36647_9_gram125_run0_eq : (box36647_9_gram105_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_9_gram125_run0 := by decide +kernel

private theorem box36647_9_gram125_run : box36647_9_gram105_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_9_gram125_run0 :=
  box36647_9_gram125_run0_eq

private def box36647_9_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram125_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram125_left : Option (Grid 11) := box36647_9_gram125_leftRows.map Grid.ofRows
private theorem box36647_9_gram125_left_eq : splitChild? row36647Orientation.signs box36647_9_gram125_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram125_left := by decide +kernel

private def box36647_9_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram125_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram125_right : Option (Grid 11) := box36647_9_gram125_rightRows.map Grid.ofRows
private theorem box36647_9_gram125_right_eq : splitChild? row36647Orientation.signs box36647_9_gram125_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram125_right := by decide +kernel

private def box36647_9_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram125_left.bind (run row36647Orientation.signs 7 0x21a66194915442a6a49686949564))).map Grid.toRows)
private def box36647_9_gram126_run0 : Option (Grid 11) := box36647_9_gram126_run0Rows.map Grid.ofRows
private theorem box36647_9_gram126_run0_eq : (box36647_9_gram125_left.bind (run row36647Orientation.signs 7 0x21a66194915442a6a49686949564)) = box36647_9_gram126_run0 := by decide +kernel

private theorem box36647_9_gram126_run : box36647_9_gram125_left.bind (run row36647Orientation.signs 7 0x21a66194915442a6a49686949564) = box36647_9_gram126_run0 :=
  box36647_9_gram126_run0_eq

private def box36647_9_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram126_run0 0 0 4 5 (60200535394214) false).map Grid.toRows)
private def box36647_9_gram126_left : Option (Grid 11) := box36647_9_gram126_leftRows.map Grid.ofRows
private theorem box36647_9_gram126_left_eq : splitChild? row36647Orientation.signs box36647_9_gram126_run0 0 0 4 5 (60200535394214) false = box36647_9_gram126_left := by decide +kernel

private def box36647_9_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram126_run0 0 0 4 5 (60200535394214) true).map Grid.toRows)
private def box36647_9_gram126_right : Option (Grid 11) := box36647_9_gram126_rightRows.map Grid.ofRows
private theorem box36647_9_gram126_right_eq : splitChild? row36647Orientation.signs box36647_9_gram126_run0 0 0 4 5 (60200535394214) true = box36647_9_gram126_right := by decide +kernel

private def box36647_9_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram126_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_9_gram127_run0 : Option (Grid 11) := box36647_9_gram127_run0Rows.map Grid.ofRows
private theorem box36647_9_gram127_run0_eq : (box36647_9_gram126_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_9_gram127_run0 := by decide +kernel

private theorem box36647_9_gram127_run : box36647_9_gram126_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_9_gram127_run0 :=
  box36647_9_gram127_run0_eq

private def box36647_9_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram127_run0 0 0 5 6 (85348871611685) false).map Grid.toRows)
private def box36647_9_gram127_left : Option (Grid 11) := box36647_9_gram127_leftRows.map Grid.ofRows
private theorem box36647_9_gram127_left_eq : splitChild? row36647Orientation.signs box36647_9_gram127_run0 0 0 5 6 (85348871611685) false = box36647_9_gram127_left := by decide +kernel

private def box36647_9_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram127_run0 0 0 5 6 (85348871611685) true).map Grid.toRows)
private def box36647_9_gram127_right : Option (Grid 11) := box36647_9_gram127_rightRows.map Grid.ofRows
private theorem box36647_9_gram127_right_eq : splitChild? row36647Orientation.signs box36647_9_gram127_run0 0 0 5 6 (85348871611685) true = box36647_9_gram127_right := by decide +kernel

private def box36647_9_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram127_left.bind (run row36647Orientation.signs 8 0x40515021a465a2654265216561546152))).map Grid.toRows)
private def box36647_9_gram128_run0 : Option (Grid 11) := box36647_9_gram128_run0Rows.map Grid.ofRows
private theorem box36647_9_gram128_run0_eq : (box36647_9_gram127_left.bind (run row36647Orientation.signs 8 0x40515021a465a2654265216561546152)) = box36647_9_gram128_run0 := by decide +kernel

private theorem box36647_9_gram128_run : box36647_9_gram127_left.bind (run row36647Orientation.signs 8 0x40515021a465a2654265216561546152) = box36647_9_gram128_run0 :=
  box36647_9_gram128_run0_eq

private def box36647_9_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram128_run0 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram128_left : Option (Grid 11) := box36647_9_gram128_leftRows.map Grid.ofRows
private theorem box36647_9_gram128_left_eq : splitChild? row36647Orientation.signs box36647_9_gram128_run0 0 0 4 6 (-185942216481570) false = box36647_9_gram128_left := by decide +kernel

private def box36647_9_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram128_run0 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram128_right : Option (Grid 11) := box36647_9_gram128_rightRows.map Grid.ofRows
private theorem box36647_9_gram128_right_eq : splitChild? row36647Orientation.signs box36647_9_gram128_run0 0 0 4 6 (-185942216481570) true = box36647_9_gram128_right := by decide +kernel

private def box36647_9_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram128_left.bind (run row36647Orientation.signs 8 0x95747492745171209254725470838742804182a681a67495a16586a4869495646154))).map Grid.toRows)
private def box36647_9_gram129_run0 : Option (Grid 11) := box36647_9_gram129_run0Rows.map Grid.ofRows
private theorem box36647_9_gram129_run0_eq : (box36647_9_gram128_left.bind (run row36647Orientation.signs 8 0x95747492745171209254725470838742804182a681a67495a16586a4869495646154)) = box36647_9_gram129_run0 := by decide +kernel

private def box36647_9_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram129_run0.bind (run row36647Orientation.signs 8 0x957474927451712092547254708387428041))).map Grid.toRows)
private def box36647_9_gram129_run8 : Option (Grid 11) := box36647_9_gram129_run8Rows.map Grid.ofRows
private theorem box36647_9_gram129_run8_eq : (box36647_9_gram129_run0.bind (run row36647Orientation.signs 8 0x957474927451712092547254708387428041)) = box36647_9_gram129_run8 := by decide +kernel

private def box36647_9_gram129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram129_run8.bind (run row36647Orientation.signs 1 0x9574))).map Grid.toRows)
private def box36647_9_gram129_run16 : Option (Grid 11) := box36647_9_gram129_run16Rows.map Grid.ofRows
private theorem box36647_9_gram129_run16_eq : (box36647_9_gram129_run8.bind (run row36647Orientation.signs 1 0x9574)) = box36647_9_gram129_run16 := by decide +kernel

private theorem box36647_9_gram129_run : box36647_9_gram128_left.bind (run row36647Orientation.signs 17 0x95747492745171209254725470838742804182a681a67495a16586a4869495646154) = box36647_9_gram129_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x95747492745171209254725470838742804182a681a67495a16586a4869495646154 box36647_9_gram129_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x957474927451712092547254708387428041 box36647_9_gram129_run8_eq (box36647_9_gram129_run16_eq))

def box36647_9_gram129 : Tree 11 := .close 17 0x95747492745171209254725470838742804182a681a67495a16586a4869495646154
private theorem box36647_9_gram129_checked : box36647_9_gram129.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram128_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram129_run (by decide +kernel)

private def box36647_9_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram128_right.bind (run row36647Orientation.signs 8 0x8073874270428061605140518641502182a681a621a674954265a16586a4819498649564916491546154546261526541))).map Grid.toRows)
private def box36647_9_gram130_run0 : Option (Grid 11) := box36647_9_gram130_run0Rows.map Grid.ofRows
private theorem box36647_9_gram130_run0_eq : (box36647_9_gram128_right.bind (run row36647Orientation.signs 8 0x8073874270428061605140518641502182a681a621a674954265a16586a4819498649564916491546154546261526541)) = box36647_9_gram130_run0 := by decide +kernel

private def box36647_9_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram130_run0.bind (run row36647Orientation.signs 8 0x8073874270428061605140518641502182a681a621a674954265a16586a48194))).map Grid.toRows)
private def box36647_9_gram130_run8 : Option (Grid 11) := box36647_9_gram130_run8Rows.map Grid.ofRows
private theorem box36647_9_gram130_run8_eq : (box36647_9_gram130_run0.bind (run row36647Orientation.signs 8 0x8073874270428061605140518641502182a681a621a674954265a16586a48194)) = box36647_9_gram130_run8 := by decide +kernel

private def box36647_9_gram130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram130_run8.bind (run row36647Orientation.signs 8 0x80738742704280616051405186415021))).map Grid.toRows)
private def box36647_9_gram130_run16 : Option (Grid 11) := box36647_9_gram130_run16Rows.map Grid.ofRows
private theorem box36647_9_gram130_run16_eq : (box36647_9_gram130_run8.bind (run row36647Orientation.signs 8 0x80738742704280616051405186415021)) = box36647_9_gram130_run16 := by decide +kernel

private theorem box36647_9_gram130_run : box36647_9_gram128_right.bind (run row36647Orientation.signs 24 0x8073874270428061605140518641502182a681a621a674954265a16586a4819498649564916491546154546261526541) = box36647_9_gram130_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x8073874270428061605140518641502182a681a621a674954265a16586a4819498649564916491546154546261526541 box36647_9_gram130_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x8073874270428061605140518641502182a681a621a674954265a16586a48194 box36647_9_gram130_run8_eq (box36647_9_gram130_run16_eq))

def box36647_9_gram130 : Tree 11 := .close 24 0x8073874270428061605140518641502182a681a621a674954265a16586a4819498649564916491546154546261526541
private theorem box36647_9_gram130_checked : box36647_9_gram130.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram128_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram130_run (by decide +kernel)

def box36647_9_gram128 : Tree 11 := .split 8 0x40515021a465a2654265216561546152 4 6 (-185942216481570) box36647_9_gram129 box36647_9_gram130
private theorem box36647_9_gram128_checked : box36647_9_gram128.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram127_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram128_run box36647_9_gram128_left_eq box36647_9_gram128_right_eq box36647_9_gram129_checked box36647_9_gram130_checked

private def box36647_9_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram127_right.bind (run row36647Orientation.signs 8 0x42a621a6a1656154a452645242a6a452a26542656152))).map Grid.toRows)
private def box36647_9_gram131_run0 : Option (Grid 11) := box36647_9_gram131_run0Rows.map Grid.ofRows
private theorem box36647_9_gram131_run0_eq : (box36647_9_gram127_right.bind (run row36647Orientation.signs 8 0x42a621a6a1656154a452645242a6a452a26542656152)) = box36647_9_gram131_run0 := by decide +kernel

private def box36647_9_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram131_run0.bind (run row36647Orientation.signs 3 0x42a621a6a165))).map Grid.toRows)
private def box36647_9_gram131_run8 : Option (Grid 11) := box36647_9_gram131_run8Rows.map Grid.ofRows
private theorem box36647_9_gram131_run8_eq : (box36647_9_gram131_run0.bind (run row36647Orientation.signs 3 0x42a621a6a165)) = box36647_9_gram131_run8 := by decide +kernel

private theorem box36647_9_gram131_run : box36647_9_gram127_right.bind (run row36647Orientation.signs 11 0x42a621a6a1656154a452645242a6a452a26542656152) = box36647_9_gram131_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x42a621a6a1656154a452645242a6a452a26542656152 box36647_9_gram131_run0_eq (box36647_9_gram131_run8_eq)

private def box36647_9_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram131_run8 0 0 4 6 (-186410576043491) false).map Grid.toRows)
private def box36647_9_gram131_left : Option (Grid 11) := box36647_9_gram131_leftRows.map Grid.ofRows
private theorem box36647_9_gram131_left_eq : splitChild? row36647Orientation.signs box36647_9_gram131_run8 0 0 4 6 (-186410576043491) false = box36647_9_gram131_left := by decide +kernel

private def box36647_9_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram131_run8 0 0 4 6 (-186410576043491) true).map Grid.toRows)
private def box36647_9_gram131_right : Option (Grid 11) := box36647_9_gram131_rightRows.map Grid.ofRows
private theorem box36647_9_gram131_right_eq : splitChild? row36647Orientation.signs box36647_9_gram131_run8 0 0 4 6 (-186410576043491) true = box36647_9_gram131_right := by decide +kernel

private def box36647_9_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram131_left.bind (run row36647Orientation.signs 8 0x957474927451712092547254715470838742804182a642a681a67495a16586a4869495646154a45240515021))).map Grid.toRows)
private def box36647_9_gram132_run0 : Option (Grid 11) := box36647_9_gram132_run0Rows.map Grid.ofRows
private theorem box36647_9_gram132_run0_eq : (box36647_9_gram131_left.bind (run row36647Orientation.signs 8 0x957474927451712092547254715470838742804182a642a681a67495a16586a4869495646154a45240515021)) = box36647_9_gram132_run0 := by decide +kernel

private def box36647_9_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram132_run0.bind (run row36647Orientation.signs 8 0x957474927451712092547254715470838742804182a642a681a67495))).map Grid.toRows)
private def box36647_9_gram132_run8 : Option (Grid 11) := box36647_9_gram132_run8Rows.map Grid.ofRows
private theorem box36647_9_gram132_run8_eq : (box36647_9_gram132_run0.bind (run row36647Orientation.signs 8 0x957474927451712092547254715470838742804182a642a681a67495)) = box36647_9_gram132_run8 := by decide +kernel

private def box36647_9_gram132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram132_run8.bind (run row36647Orientation.signs 6 0x957474927451712092547254))).map Grid.toRows)
private def box36647_9_gram132_run16 : Option (Grid 11) := box36647_9_gram132_run16Rows.map Grid.ofRows
private theorem box36647_9_gram132_run16_eq : (box36647_9_gram132_run8.bind (run row36647Orientation.signs 6 0x957474927451712092547254)) = box36647_9_gram132_run16 := by decide +kernel

private theorem box36647_9_gram132_run : box36647_9_gram131_left.bind (run row36647Orientation.signs 22 0x957474927451712092547254715470838742804182a642a681a67495a16586a4869495646154a45240515021) = box36647_9_gram132_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x957474927451712092547254715470838742804182a642a681a67495a16586a4869495646154a45240515021 box36647_9_gram132_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x957474927451712092547254715470838742804182a642a681a67495 box36647_9_gram132_run8_eq (box36647_9_gram132_run16_eq))

def box36647_9_gram132 : Tree 11 := .close 22 0x957474927451712092547254715470838742804182a642a681a67495a16586a4869495646154a45240515021
private theorem box36647_9_gram132_checked : box36647_9_gram132.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram131_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram132_run (by decide +kernel)

private def box36647_9_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram131_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_9_gram133_run0 : Option (Grid 11) := box36647_9_gram133_run0Rows.map Grid.ofRows
private theorem box36647_9_gram133_run0_eq : (box36647_9_gram131_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_9_gram133_run0 := by decide +kernel

private theorem box36647_9_gram133_run : box36647_9_gram131_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_9_gram133_run0 :=
  box36647_9_gram133_run0_eq

def box36647_9_gram133 : Tree 11 := .close 1 0x6541
private theorem box36647_9_gram133_checked : box36647_9_gram133.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram131_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram133_run (by decide +kernel)

def box36647_9_gram131 : Tree 11 := .split 11 0x42a621a6a1656154a452645242a6a452a26542656152 4 6 (-186410576043491) box36647_9_gram132 box36647_9_gram133
private theorem box36647_9_gram131_checked : box36647_9_gram131.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram127_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram131_run box36647_9_gram131_left_eq box36647_9_gram131_right_eq box36647_9_gram132_checked box36647_9_gram133_checked

def box36647_9_gram127 : Tree 11 := .split 1 0x4251 5 6 (85348871611685) box36647_9_gram128 box36647_9_gram131
private theorem box36647_9_gram127_checked : box36647_9_gram127.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram126_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram127_run box36647_9_gram127_left_eq box36647_9_gram127_right_eq box36647_9_gram128_checked box36647_9_gram131_checked

private def box36647_9_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram126_right.bind (run row36647Orientation.signs 7 0x32102154312042a62154a4524251))).map Grid.toRows)
private def box36647_9_gram134_run0 : Option (Grid 11) := box36647_9_gram134_run0Rows.map Grid.ofRows
private theorem box36647_9_gram134_run0_eq : (box36647_9_gram126_right.bind (run row36647Orientation.signs 7 0x32102154312042a62154a4524251)) = box36647_9_gram134_run0 := by decide +kernel

private theorem box36647_9_gram134_run : box36647_9_gram126_right.bind (run row36647Orientation.signs 7 0x32102154312042a62154a4524251) = box36647_9_gram134_run0 :=
  box36647_9_gram134_run0_eq

private def box36647_9_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram134_run0 0 0 5 6 (85348871611685) false).map Grid.toRows)
private def box36647_9_gram134_left : Option (Grid 11) := box36647_9_gram134_leftRows.map Grid.ofRows
private theorem box36647_9_gram134_left_eq : splitChild? row36647Orientation.signs box36647_9_gram134_run0 0 0 5 6 (85348871611685) false = box36647_9_gram134_left := by decide +kernel

private def box36647_9_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram134_run0 0 0 5 6 (85348871611685) true).map Grid.toRows)
private def box36647_9_gram134_right : Option (Grid 11) := box36647_9_gram134_rightRows.map Grid.ofRows
private theorem box36647_9_gram134_right_eq : splitChild? row36647Orientation.signs box36647_9_gram134_run0 0 0 5 6 (85348871611685) true = box36647_9_gram134_right := by decide +kernel

private def box36647_9_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram134_left.bind (run row36647Orientation.signs 8 0x4051a4525021a2654265216561546152))).map Grid.toRows)
private def box36647_9_gram135_run0 : Option (Grid 11) := box36647_9_gram135_run0Rows.map Grid.ofRows
private theorem box36647_9_gram135_run0_eq : (box36647_9_gram134_left.bind (run row36647Orientation.signs 8 0x4051a4525021a2654265216561546152)) = box36647_9_gram135_run0 := by decide +kernel

private theorem box36647_9_gram135_run : box36647_9_gram134_left.bind (run row36647Orientation.signs 8 0x4051a4525021a2654265216561546152) = box36647_9_gram135_run0 :=
  box36647_9_gram135_run0_eq

private def box36647_9_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram135_run0 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram135_left : Option (Grid 11) := box36647_9_gram135_leftRows.map Grid.ofRows
private theorem box36647_9_gram135_left_eq : splitChild? row36647Orientation.signs box36647_9_gram135_run0 0 0 4 6 (-185942216481570) false = box36647_9_gram135_left := by decide +kernel

private def box36647_9_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram135_run0 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram135_right : Option (Grid 11) := box36647_9_gram135_rightRows.map Grid.ofRows
private theorem box36647_9_gram135_right_eq : splitChild? row36647Orientation.signs box36647_9_gram135_run0 0 0 4 6 (-185942216481570) true = box36647_9_gram135_right := by decide +kernel

private def box36647_9_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram135_left.bind (run row36647Orientation.signs 8 0x64977496769476547492745171209254725470838742804182a642a681a67495a16586a4869495646154))).map Grid.toRows)
private def box36647_9_gram136_run0 : Option (Grid 11) := box36647_9_gram136_run0Rows.map Grid.ofRows
private theorem box36647_9_gram136_run0_eq : (box36647_9_gram135_left.bind (run row36647Orientation.signs 8 0x64977496769476547492745171209254725470838742804182a642a681a67495a16586a4869495646154)) = box36647_9_gram136_run0 := by decide +kernel

private def box36647_9_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram136_run0.bind (run row36647Orientation.signs 8 0x64977496769476547492745171209254725470838742804182a6))).map Grid.toRows)
private def box36647_9_gram136_run8 : Option (Grid 11) := box36647_9_gram136_run8Rows.map Grid.ofRows
private theorem box36647_9_gram136_run8_eq : (box36647_9_gram136_run0.bind (run row36647Orientation.signs 8 0x64977496769476547492745171209254725470838742804182a6)) = box36647_9_gram136_run8 := by decide +kernel

private def box36647_9_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram136_run8.bind (run row36647Orientation.signs 5 0x64977496769476547492))).map Grid.toRows)
private def box36647_9_gram136_run16 : Option (Grid 11) := box36647_9_gram136_run16Rows.map Grid.ofRows
private theorem box36647_9_gram136_run16_eq : (box36647_9_gram136_run8.bind (run row36647Orientation.signs 5 0x64977496769476547492)) = box36647_9_gram136_run16 := by decide +kernel

private theorem box36647_9_gram136_run : box36647_9_gram135_left.bind (run row36647Orientation.signs 21 0x64977496769476547492745171209254725470838742804182a642a681a67495a16586a4869495646154) = box36647_9_gram136_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x64977496769476547492745171209254725470838742804182a642a681a67495a16586a4869495646154 box36647_9_gram136_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x64977496769476547492745171209254725470838742804182a6 box36647_9_gram136_run8_eq (box36647_9_gram136_run16_eq))

def box36647_9_gram136 : Tree 11 := .close 21 0x64977496769476547492745171209254725470838742804182a642a681a67495a16586a4869495646154
private theorem box36647_9_gram136_checked : box36647_9_gram136.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram135_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram136_run (by decide +kernel)

private def box36647_9_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram135_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_9_gram137_run0 : Option (Grid 11) := box36647_9_gram137_run0Rows.map Grid.ofRows
private theorem box36647_9_gram137_run0_eq : (box36647_9_gram135_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_9_gram137_run0 := by decide +kernel

private theorem box36647_9_gram137_run : box36647_9_gram135_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_9_gram137_run0 :=
  box36647_9_gram137_run0_eq

def box36647_9_gram137 : Tree 11 := .close 1 0x6541
private theorem box36647_9_gram137_checked : box36647_9_gram137.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram135_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram137_run (by decide +kernel)

def box36647_9_gram135 : Tree 11 := .split 8 0x4051a4525021a2654265216561546152 4 6 (-185942216481570) box36647_9_gram136 box36647_9_gram137
private theorem box36647_9_gram135_checked : box36647_9_gram135.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram134_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram135_run box36647_9_gram135_left_eq box36647_9_gram135_right_eq box36647_9_gram136_checked box36647_9_gram137_checked

private def box36647_9_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram134_right.bind (run row36647Orientation.signs 8 0x543043a853979564a342934240515021324043a82154a4526452a3424051502143a842a62154a452645242a69254a452645242a69564a452645242a6a465a265))).map Grid.toRows)
private def box36647_9_gram138_run0 : Option (Grid 11) := box36647_9_gram138_run0Rows.map Grid.ofRows
private theorem box36647_9_gram138_run0_eq : (box36647_9_gram134_right.bind (run row36647Orientation.signs 8 0x543043a853979564a342934240515021324043a82154a4526452a3424051502143a842a62154a452645242a69254a452645242a69564a452645242a6a465a265)) = box36647_9_gram138_run0 := by decide +kernel

private def box36647_9_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram138_run0.bind (run row36647Orientation.signs 8 0x543043a853979564a342934240515021324043a82154a4526452a3424051502143a842a62154a452645242a69254a452))).map Grid.toRows)
private def box36647_9_gram138_run8 : Option (Grid 11) := box36647_9_gram138_run8Rows.map Grid.ofRows
private theorem box36647_9_gram138_run8_eq : (box36647_9_gram138_run0.bind (run row36647Orientation.signs 8 0x543043a853979564a342934240515021324043a82154a4526452a3424051502143a842a62154a452645242a69254a452)) = box36647_9_gram138_run8 := by decide +kernel

private def box36647_9_gram138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram138_run8.bind (run row36647Orientation.signs 8 0x543043a853979564a342934240515021324043a82154a4526452a34240515021))).map Grid.toRows)
private def box36647_9_gram138_run16 : Option (Grid 11) := box36647_9_gram138_run16Rows.map Grid.ofRows
private theorem box36647_9_gram138_run16_eq : (box36647_9_gram138_run8.bind (run row36647Orientation.signs 8 0x543043a853979564a342934240515021324043a82154a4526452a34240515021)) = box36647_9_gram138_run16 := by decide +kernel

private def box36647_9_gram138_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram138_run16.bind (run row36647Orientation.signs 8 0x543043a853979564a342934240515021))).map Grid.toRows)
private def box36647_9_gram138_run24 : Option (Grid 11) := box36647_9_gram138_run24Rows.map Grid.ofRows
private theorem box36647_9_gram138_run24_eq : (box36647_9_gram138_run16.bind (run row36647Orientation.signs 8 0x543043a853979564a342934240515021)) = box36647_9_gram138_run24 := by decide +kernel

private theorem box36647_9_gram138_run : box36647_9_gram134_right.bind (run row36647Orientation.signs 32 0x543043a853979564a342934240515021324043a82154a4526452a3424051502143a842a62154a452645242a69254a452645242a69564a452645242a6a465a265) = box36647_9_gram138_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x543043a853979564a342934240515021324043a82154a4526452a3424051502143a842a62154a452645242a69254a452645242a69564a452645242a6a465a265 box36647_9_gram138_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x543043a853979564a342934240515021324043a82154a4526452a3424051502143a842a62154a452645242a69254a452 box36647_9_gram138_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x543043a853979564a342934240515021324043a82154a4526452a34240515021 box36647_9_gram138_run16_eq (box36647_9_gram138_run24_eq)))

def box36647_9_gram138 : Tree 11 := .close 32 0x543043a853979564a342934240515021324043a82154a4526452a3424051502143a842a62154a452645242a69254a452645242a69564a452645242a6a465a265
private theorem box36647_9_gram138_checked : box36647_9_gram138.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram134_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram138_run (by decide +kernel)

def box36647_9_gram134 : Tree 11 := .split 7 0x32102154312042a62154a4524251 5 6 (85348871611685) box36647_9_gram135 box36647_9_gram138
private theorem box36647_9_gram134_checked : box36647_9_gram134.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram126_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram134_run box36647_9_gram134_left_eq box36647_9_gram134_right_eq box36647_9_gram135_checked box36647_9_gram138_checked

def box36647_9_gram126 : Tree 11 := .split 7 0x21a66194915442a6a49686949564 4 5 (60200535394214) box36647_9_gram127 box36647_9_gram134
private theorem box36647_9_gram126_checked : box36647_9_gram126.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram125_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram126_run box36647_9_gram126_left_eq box36647_9_gram126_right_eq box36647_9_gram127_checked box36647_9_gram134_checked

private def box36647_9_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram125_right.bind (run row36647Orientation.signs 6 0x54626542425142a621a66194))).map Grid.toRows)
private def box36647_9_gram139_run0 : Option (Grid 11) := box36647_9_gram139_run0Rows.map Grid.ofRows
private theorem box36647_9_gram139_run0_eq : (box36647_9_gram125_right.bind (run row36647Orientation.signs 6 0x54626542425142a621a66194)) = box36647_9_gram139_run0 := by decide +kernel

private theorem box36647_9_gram139_run : box36647_9_gram125_right.bind (run row36647Orientation.signs 6 0x54626542425142a621a66194) = box36647_9_gram139_run0 :=
  box36647_9_gram139_run0_eq

def box36647_9_gram139 : Tree 11 := .close 6 0x54626542425142a621a66194
private theorem box36647_9_gram139_checked : box36647_9_gram139.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram125_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram139_run (by decide +kernel)

def box36647_9_gram125 : Tree 11 := .split 1 0xa265 4 6 (-173368048372835) box36647_9_gram126 box36647_9_gram139
private theorem box36647_9_gram125_checked : box36647_9_gram125.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram105_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram125_run box36647_9_gram125_left_eq box36647_9_gram125_right_eq box36647_9_gram126_checked box36647_9_gram139_checked

def box36647_9_gram105 : Tree 11 := .split 2 0x91549564 5 6 (72774703502950) box36647_9_gram106 box36647_9_gram125
theorem box36647_9_gram105_checked : box36647_9_gram105.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram104_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram105_run box36647_9_gram105_left_eq box36647_9_gram105_right_eq box36647_9_gram106_checked box36647_9_gram125_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
