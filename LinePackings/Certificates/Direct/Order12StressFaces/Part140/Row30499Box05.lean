module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30499 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30499_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30499Pattern row30499Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box30499_5_start : Option (Grid 12) := box30499_5_startRows.map Grid.ofRows
private theorem box30499_5_start_eq : (some (angleStart row30499Pattern row30499Cuts (207112806300908, 207482242207841))) = box30499_5_start := by decide +kernel

private def box30499_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_5_start.bind (run row30499Orientation.signs 15 0x70a2a072326065b792a742a7b497a38770a687a286a2a08260828762a062))).map Grid.toRows)
private def box30499_5_gram0_run0 : Option (Grid 12) := box30499_5_gram0_run0Rows.map Grid.ofRows
private theorem box30499_5_gram0_run0_eq : (box30499_5_start.bind (run row30499Orientation.signs 15 0x70a2a072326065b792a742a7b497a38770a687a286a2a08260828762a062)) = box30499_5_gram0_run0 := by decide +kernel

private theorem box30499_5_gram0_run : box30499_5_start.bind (run row30499Orientation.signs 15 0x70a2a072326065b792a742a7b497a38770a687a286a2a08260828762a062) = box30499_5_gram0_run0 :=
  box30499_5_gram0_run0_eq

private def box30499_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_5_gram0_run0 0 0 5 10 (81053696755981) false).map Grid.toRows)
private def box30499_5_gram0_left : Option (Grid 12) := box30499_5_gram0_leftRows.map Grid.ofRows
private theorem box30499_5_gram0_left_eq : splitChild? row30499Orientation.signs box30499_5_gram0_run0 0 0 5 10 (81053696755981) false = box30499_5_gram0_left := by decide +kernel

private def box30499_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_5_gram0_run0 0 0 5 10 (81053696755981) true).map Grid.toRows)
private def box30499_5_gram0_right : Option (Grid 12) := box30499_5_gram0_rightRows.map Grid.ofRows
private theorem box30499_5_gram0_right_eq : splitChild? row30499Orientation.signs box30499_5_gram0_run0 0 0 5 10 (81053696755981) true = box30499_5_gram0_right := by decide +kernel

private def box30499_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_5_gram0_left.bind (run row30499Orientation.signs 17 0x719454719175719454979175719495b791757562712065a2215095b765a775a250a2))).map Grid.toRows)
private def box30499_5_gram1_run0 : Option (Grid 12) := box30499_5_gram1_run0Rows.map Grid.ofRows
private theorem box30499_5_gram1_run0_eq : (box30499_5_gram0_left.bind (run row30499Orientation.signs 17 0x719454719175719454979175719495b791757562712065a2215095b765a775a250a2)) = box30499_5_gram1_run0 := by decide +kernel

private theorem box30499_5_gram1_run : box30499_5_gram0_left.bind (run row30499Orientation.signs 17 0x719454719175719454979175719495b791757562712065a2215095b765a775a250a2) = box30499_5_gram1_run0 :=
  box30499_5_gram1_run0_eq

private def box30499_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_5_gram1_run0 0 0 5 10 (52185551808947) false).map Grid.toRows)
private def box30499_5_gram1_left : Option (Grid 12) := box30499_5_gram1_leftRows.map Grid.ofRows
private theorem box30499_5_gram1_left_eq : splitChild? row30499Orientation.signs box30499_5_gram1_run0 0 0 5 10 (52185551808947) false = box30499_5_gram1_left := by decide +kernel

private def box30499_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_5_gram1_run0 0 0 5 10 (52185551808947) true).map Grid.toRows)
private def box30499_5_gram1_right : Option (Grid 12) := box30499_5_gram1_rightRows.map Grid.ofRows
private theorem box30499_5_gram1_right_eq : splitChild? row30499Orientation.signs box30499_5_gram1_run0 0 0 5 10 (52185551808947) true = box30499_5_gram1_right := by decide +kernel

private def box30499_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_5_gram1_left.bind (run row30499Orientation.signs 12 0x42b942a992a792a5a975b475b265a95475a265a254a24251))).map Grid.toRows)
private def box30499_5_gram2_run0 : Option (Grid 12) := box30499_5_gram2_run0Rows.map Grid.ofRows
private theorem box30499_5_gram2_run0_eq : (box30499_5_gram1_left.bind (run row30499Orientation.signs 12 0x42b942a992a792a5a975b475b265a95475a265a254a24251)) = box30499_5_gram2_run0 := by decide +kernel

private theorem box30499_5_gram2_run : box30499_5_gram1_left.bind (run row30499Orientation.signs 12 0x42b942a992a792a5a975b475b265a95475a265a254a24251) = box30499_5_gram2_run0 :=
  box30499_5_gram2_run0_eq

def box30499_5_gram2 : Tree 12 := .close 12 0x42b942a992a792a5a975b475b265a95475a265a254a24251
private theorem box30499_5_gram2_checked : box30499_5_gram2.checkToFrom row30499Orientation.signs (fun _ => false) box30499_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box30499_5_gram2_run (by decide +kernel)

private def box30499_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_5_gram1_right.bind (run row30499Orientation.signs 21 0x71a5719591a4a194957171b9a975b175917591a4a1947194756295b774a5a975917575a265a2a1525471))).map Grid.toRows)
private def box30499_5_gram3_run0 : Option (Grid 12) := box30499_5_gram3_run0Rows.map Grid.ofRows
private theorem box30499_5_gram3_run0_eq : (box30499_5_gram1_right.bind (run row30499Orientation.signs 21 0x71a5719591a4a194957171b9a975b175917591a4a1947194756295b774a5a975917575a265a2a1525471)) = box30499_5_gram3_run0 := by decide +kernel

private theorem box30499_5_gram3_run : box30499_5_gram1_right.bind (run row30499Orientation.signs 21 0x71a5719591a4a194957171b9a975b175917591a4a1947194756295b774a5a975917575a265a2a1525471) = box30499_5_gram3_run0 :=
  box30499_5_gram3_run0_eq

def box30499_5_gram3 : Tree 12 := .close 21 0x71a5719591a4a194957171b9a975b175917591a4a1947194756295b774a5a975917575a265a2a1525471
private theorem box30499_5_gram3_checked : box30499_5_gram3.checkToFrom row30499Orientation.signs (fun _ => false) box30499_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box30499_5_gram3_run (by decide +kernel)

def box30499_5_gram1 : Tree 12 := .split 17 0x719454719175719454979175719495b791757562712065a2215095b765a775a250a2 5 10 (52185551808947) box30499_5_gram2 box30499_5_gram3
private theorem box30499_5_gram1_checked : box30499_5_gram1.checkToFrom row30499Orientation.signs (fun _ => false) box30499_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30499_5_gram1_run box30499_5_gram1_left_eq box30499_5_gram1_right_eq box30499_5_gram2_checked box30499_5_gram3_checked

private theorem box30499_5_gram4_run : box30499_5_gram0_right.bind (run row30499Orientation.signs 0 0x0) = box30499_5_gram0_right :=
  run_from_zero row30499Orientation.signs 0 box30499_5_gram0_right

private def box30499_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_5_gram0_right 0 0 5 10 (109921841703015) false).map Grid.toRows)
private def box30499_5_gram4_left : Option (Grid 12) := box30499_5_gram4_leftRows.map Grid.ofRows
private theorem box30499_5_gram4_left_eq : splitChild? row30499Orientation.signs box30499_5_gram0_right 0 0 5 10 (109921841703015) false = box30499_5_gram4_left := by decide +kernel

private def box30499_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_5_gram0_right 0 0 5 10 (109921841703015) true).map Grid.toRows)
private def box30499_5_gram4_right : Option (Grid 12) := box30499_5_gram4_rightRows.map Grid.ofRows
private theorem box30499_5_gram4_right_eq : splitChild? row30499Orientation.signs box30499_5_gram0_right 0 0 5 10 (109921841703015) true = box30499_5_gram4_right := by decide +kernel

private def box30499_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_5_gram4_left.bind (run row30499Orientation.signs 32 0x9175217571947120917521757194917571947120917521757194917571947120917521757194712091752175719491757194806363a791757194a3823260712091756072405171b0215071205497a38787a286a2b0a270a250a2a0827562b052215095b782a5ba75b26575a265a250a2))).map Grid.toRows)
private def box30499_5_gram5_run0 : Option (Grid 12) := box30499_5_gram5_run0Rows.map Grid.ofRows
private theorem box30499_5_gram5_run0_eq : (box30499_5_gram4_left.bind (run row30499Orientation.signs 32 0x9175217571947120917521757194917571947120917521757194917571947120917521757194712091752175719491757194806363a791757194a3823260712091756072405171b0215071205497a38787a286a2b0a270a250a2a0827562b052215095b782a5ba75b26575a265a250a2)) = box30499_5_gram5_run0 := by decide +kernel

private def box30499_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_5_gram5_run0.bind (run row30499Orientation.signs 24 0x917521757194712091752175719491757194712091752175719491757194712091752175719471209175217571949175))).map Grid.toRows)
private def box30499_5_gram5_run32 : Option (Grid 12) := box30499_5_gram5_run32Rows.map Grid.ofRows
private theorem box30499_5_gram5_run32_eq : (box30499_5_gram5_run0.bind (run row30499Orientation.signs 24 0x917521757194712091752175719491757194712091752175719491757194712091752175719471209175217571949175)) = box30499_5_gram5_run32 := by decide +kernel

private theorem box30499_5_gram5_run : box30499_5_gram4_left.bind (run row30499Orientation.signs 56 0x9175217571947120917521757194917571947120917521757194917571947120917521757194712091752175719491757194806363a791757194a3823260712091756072405171b0215071205497a38787a286a2b0a270a250a2a0827562b052215095b782a5ba75b26575a265a250a2) = box30499_5_gram5_run32 :=
  run_from_eq row30499Orientation.signs 32 24 0x9175217571947120917521757194917571947120917521757194917571947120917521757194712091752175719491757194806363a791757194a3823260712091756072405171b0215071205497a38787a286a2b0a270a250a2a0827562b052215095b782a5ba75b26575a265a250a2 box30499_5_gram5_run0_eq (box30499_5_gram5_run32_eq)

private def box30499_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_5_gram5_run32 0 0 5 10 (95487769229498) false).map Grid.toRows)
private def box30499_5_gram5_left : Option (Grid 12) := box30499_5_gram5_leftRows.map Grid.ofRows
private theorem box30499_5_gram5_left_eq : splitChild? row30499Orientation.signs box30499_5_gram5_run32 0 0 5 10 (95487769229498) false = box30499_5_gram5_left := by decide +kernel

private def box30499_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_5_gram5_run32 0 0 5 10 (95487769229498) true).map Grid.toRows)
private def box30499_5_gram5_right : Option (Grid 12) := box30499_5_gram5_rightRows.map Grid.ofRows
private theorem box30499_5_gram5_right_eq : splitChild? row30499Orientation.signs box30499_5_gram5_run32 0 0 5 10 (95487769229498) true = box30499_5_gram5_right := by decide +kernel

private def box30499_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_5_gram5_left.bind (run row30499Orientation.signs 20 0x10a5a1b450a4a194a0824051504154b7b49774a582a540a5a975b475b175b76575a265a250a25471))).map Grid.toRows)
private def box30499_5_gram6_run0 : Option (Grid 12) := box30499_5_gram6_run0Rows.map Grid.ofRows
private theorem box30499_5_gram6_run0_eq : (box30499_5_gram5_left.bind (run row30499Orientation.signs 20 0x10a5a1b450a4a194a0824051504154b7b49774a582a540a5a975b475b175b76575a265a250a25471)) = box30499_5_gram6_run0 := by decide +kernel

private theorem box30499_5_gram6_run : box30499_5_gram5_left.bind (run row30499Orientation.signs 20 0x10a5a1b450a4a194a0824051504154b7b49774a582a540a5a975b475b175b76575a265a250a25471) = box30499_5_gram6_run0 :=
  box30499_5_gram6_run0_eq

def box30499_5_gram6 : Tree 12 := .close 20 0x10a5a1b450a4a194a0824051504154b7b49774a582a540a5a975b475b175b76575a265a250a25471
private theorem box30499_5_gram6_checked : box30499_5_gram6.checkToFrom row30499Orientation.signs (fun _ => false) box30499_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box30499_5_gram6_run (by decide +kernel)

private def box30499_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_5_gram5_right.bind (run row30499Orientation.signs 32 0x8073874384a280a270a2a082a04242514051542142a0218043b950a842a581a521a5b475a1b4a154a0548163806387a286a2a0824082ba625471b3714051504142803160712050a863a75497a38740a687a584a582a542a5b4756475b175a17561752175b265719475a265a2615254717120))).map Grid.toRows)
private def box30499_5_gram7_run0 : Option (Grid 12) := box30499_5_gram7_run0Rows.map Grid.ofRows
private theorem box30499_5_gram7_run0_eq : (box30499_5_gram5_right.bind (run row30499Orientation.signs 32 0x8073874384a280a270a2a082a04242514051542142a0218043b950a842a581a521a5b475a1b4a154a0548163806387a286a2a0824082ba625471b3714051504142803160712050a863a75497a38740a687a584a582a542a5b4756475b175a17561752175b265719475a265a2615254717120)) = box30499_5_gram7_run0 := by decide +kernel

private def box30499_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_5_gram7_run0.bind (run row30499Orientation.signs 25 0x8073874384a280a270a2a082a04242514051542142a0218043b950a842a581a521a5b475a1b4a154a0548163806387a286a2))).map Grid.toRows)
private def box30499_5_gram7_run32 : Option (Grid 12) := box30499_5_gram7_run32Rows.map Grid.ofRows
private theorem box30499_5_gram7_run32_eq : (box30499_5_gram7_run0.bind (run row30499Orientation.signs 25 0x8073874384a280a270a2a082a04242514051542142a0218043b950a842a581a521a5b475a1b4a154a0548163806387a286a2)) = box30499_5_gram7_run32 := by decide +kernel

private theorem box30499_5_gram7_run : box30499_5_gram5_right.bind (run row30499Orientation.signs 57 0x8073874384a280a270a2a082a04242514051542142a0218043b950a842a581a521a5b475a1b4a154a0548163806387a286a2a0824082ba625471b3714051504142803160712050a863a75497a38740a687a584a582a542a5b4756475b175a17561752175b265719475a265a2615254717120) = box30499_5_gram7_run32 :=
  run_from_eq row30499Orientation.signs 32 25 0x8073874384a280a270a2a082a04242514051542142a0218043b950a842a581a521a5b475a1b4a154a0548163806387a286a2a0824082ba625471b3714051504142803160712050a863a75497a38740a687a584a582a542a5b4756475b175a17561752175b265719475a265a2615254717120 box30499_5_gram7_run0_eq (box30499_5_gram7_run32_eq)

def box30499_5_gram7 : Tree 12 := .close 57 0x8073874384a280a270a2a082a04242514051542142a0218043b950a842a581a521a5b475a1b4a154a0548163806387a286a2a0824082ba625471b3714051504142803160712050a863a75497a38740a687a584a582a542a5b4756475b175a17561752175b265719475a265a2615254717120
private theorem box30499_5_gram7_checked : box30499_5_gram7.checkToFrom row30499Orientation.signs (fun _ => false) box30499_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box30499_5_gram7_run (by decide +kernel)

def box30499_5_gram5 : Tree 12 := .split 56 0x9175217571947120917521757194917571947120917521757194917571947120917521757194712091752175719491757194806363a791757194a3823260712091756072405171b0215071205497a38787a286a2b0a270a250a2a0827562b052215095b782a5ba75b26575a265a250a2 5 10 (95487769229498) box30499_5_gram6 box30499_5_gram7
private theorem box30499_5_gram5_checked : box30499_5_gram5.checkToFrom row30499Orientation.signs (fun _ => false) box30499_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box30499_5_gram5_run box30499_5_gram5_left_eq box30499_5_gram5_right_eq box30499_5_gram6_checked box30499_5_gram7_checked

private def box30499_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_5_gram4_right.bind (run row30499Orientation.signs 32 0x504140ba50a854b7b4979783806387a286a2b4a274a2b0a29842a042405142a092ba50a863a7a38782b59274806387a286a284a27562a942a0424051b8a042a0428092ba50a865b740a682b5a954806384a25471405171b0b8a0428050a863a7a387806387a286a284a254a2b0a2a0826072756295b765b742a682b542a5a9756475b175547171b0b8a07120541040ba63a78063b0a2a372ba627562405150a8a5b765b732a7b7a5b2a5a37565a254a250a2ba52))).map Grid.toRows)
private def box30499_5_gram8_run0 : Option (Grid 12) := box30499_5_gram8_run0Rows.map Grid.ofRows
private theorem box30499_5_gram8_run0_eq : (box30499_5_gram4_right.bind (run row30499Orientation.signs 32 0x504140ba50a854b7b4979783806387a286a2b4a274a2b0a29842a042405142a092ba50a863a7a38782b59274806387a286a284a27562a942a0424051b8a042a0428092ba50a865b740a682b5a954806384a25471405171b0b8a0428050a863a7a387806387a286a284a254a2b0a2a0826072756295b765b742a682b542a5a9756475b175547171b0b8a07120541040ba63a78063b0a2a372ba627562405150a8a5b765b732a7b7a5b2a5a37565a254a250a2ba52)) = box30499_5_gram8_run0 := by decide +kernel

private def box30499_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_5_gram8_run0.bind (run row30499Orientation.signs 32 0x504140ba50a854b7b4979783806387a286a2b4a274a2b0a29842a042405142a092ba50a863a7a38782b59274806387a286a284a27562a942a0424051b8a042a0428092ba50a865b740a682b5a954806384a25471405171b0b8a0428050a863a7a387806387a286a284a254a2b0a2a08260727562))).map Grid.toRows)
private def box30499_5_gram8_run32 : Option (Grid 12) := box30499_5_gram8_run32Rows.map Grid.ofRows
private theorem box30499_5_gram8_run32_eq : (box30499_5_gram8_run0.bind (run row30499Orientation.signs 32 0x504140ba50a854b7b4979783806387a286a2b4a274a2b0a29842a042405142a092ba50a863a7a38782b59274806387a286a284a27562a942a0424051b8a042a0428092ba50a865b740a682b5a954806384a25471405171b0b8a0428050a863a7a387806387a286a284a254a2b0a2a08260727562)) = box30499_5_gram8_run32 := by decide +kernel

private def box30499_5_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_5_gram8_run32.bind (run row30499Orientation.signs 26 0x504140ba50a854b7b4979783806387a286a2b4a274a2b0a29842a042405142a092ba50a863a7a38782b59274806387a286a284a2))).map Grid.toRows)
private def box30499_5_gram8_run64 : Option (Grid 12) := box30499_5_gram8_run64Rows.map Grid.ofRows
private theorem box30499_5_gram8_run64_eq : (box30499_5_gram8_run32.bind (run row30499Orientation.signs 26 0x504140ba50a854b7b4979783806387a286a2b4a274a2b0a29842a042405142a092ba50a863a7a38782b59274806387a286a284a2)) = box30499_5_gram8_run64 := by decide +kernel

private theorem box30499_5_gram8_run : box30499_5_gram4_right.bind (run row30499Orientation.signs 90 0x504140ba50a854b7b4979783806387a286a2b4a274a2b0a29842a042405142a092ba50a863a7a38782b59274806387a286a284a27562a942a0424051b8a042a0428092ba50a865b740a682b5a954806384a25471405171b0b8a0428050a863a7a387806387a286a284a254a2b0a2a0826072756295b765b742a682b542a5a9756475b175547171b0b8a07120541040ba63a78063b0a2a372ba627562405150a8a5b765b732a7b7a5b2a5a37565a254a250a2ba52) = box30499_5_gram8_run64 :=
  run_from_eq row30499Orientation.signs 32 58 0x504140ba50a854b7b4979783806387a286a2b4a274a2b0a29842a042405142a092ba50a863a7a38782b59274806387a286a284a27562a942a0424051b8a042a0428092ba50a865b740a682b5a954806384a25471405171b0b8a0428050a863a7a387806387a286a284a254a2b0a2a0826072756295b765b742a682b542a5a9756475b175547171b0b8a07120541040ba63a78063b0a2a372ba627562405150a8a5b765b732a7b7a5b2a5a37565a254a250a2ba52 box30499_5_gram8_run0_eq (run_from_eq row30499Orientation.signs 32 26 0x504140ba50a854b7b4979783806387a286a2b4a274a2b0a29842a042405142a092ba50a863a7a38782b59274806387a286a284a27562a942a0424051b8a042a0428092ba50a865b740a682b5a954806384a25471405171b0b8a0428050a863a7a387806387a286a284a254a2b0a2a08260727562 box30499_5_gram8_run32_eq (box30499_5_gram8_run64_eq))

def box30499_5_gram8 : Tree 12 := .close 90 0x504140ba50a854b7b4979783806387a286a2b4a274a2b0a29842a042405142a092ba50a863a7a38782b59274806387a286a284a27562a942a0424051b8a042a0428092ba50a865b740a682b5a954806384a25471405171b0b8a0428050a863a7a387806387a286a284a254a2b0a2a0826072756295b765b742a682b542a5a9756475b175547171b0b8a07120541040ba63a78063b0a2a372ba627562405150a8a5b765b732a7b7a5b2a5a37565a254a250a2ba52
private theorem box30499_5_gram8_checked : box30499_5_gram8.checkToFrom row30499Orientation.signs (fun _ => false) box30499_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box30499_5_gram8_run (by decide +kernel)

def box30499_5_gram4 : Tree 12 := .split 0 0x0 5 10 (109921841703015) box30499_5_gram5 box30499_5_gram8
private theorem box30499_5_gram4_checked : box30499_5_gram4.checkToFrom row30499Orientation.signs (fun _ => false) box30499_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30499_5_gram4_run box30499_5_gram4_left_eq box30499_5_gram4_right_eq box30499_5_gram5_checked box30499_5_gram8_checked

def box30499_5_gram0 : Tree 12 := .split 15 0x70a2a072326065b792a742a7b497a38770a687a286a2a08260828762a062 5 10 (81053696755981) box30499_5_gram1 box30499_5_gram4
private theorem box30499_5_gram0_checked : box30499_5_gram0.checkToFrom row30499Orientation.signs (fun _ => false) box30499_5_start = true :=
  Tree.checkToFrom_split_eq box30499_5_gram0_run box30499_5_gram0_left_eq box30499_5_gram0_right_eq box30499_5_gram1_checked box30499_5_gram4_checked

def box30499_5 : CoherenceTree 12 := .box box30499_5_gram0

theorem box30499_5_checked : box30499_5.withAngles row30499Pattern row30499Orientation.signs row30499Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30499Pattern) (s := row30499Orientation.signs) (cuts := row30499Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30499_5_gram0)
    box30499_5_start_eq box30499_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
