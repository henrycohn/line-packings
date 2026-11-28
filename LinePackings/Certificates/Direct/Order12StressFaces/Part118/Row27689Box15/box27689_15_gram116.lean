module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box15.Bounds

/-! # Gram checks for row 27689 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram104_right.bind (run row27689Orientation.signs 6 0xa087b174b193914343717031))).map Grid.toRows)
private def box27689_15_gram116_run0 : Option (Grid 12) := box27689_15_gram116_run0Rows.map Grid.ofRows
private theorem box27689_15_gram116_run0_eq : (box27689_15_gram104_right.bind (run row27689Orientation.signs 6 0xa087b174b193914343717031)) = box27689_15_gram116_run0 := by decide +kernel

private theorem box27689_15_gram116_run : box27689_15_gram104_right.bind (run row27689Orientation.signs 6 0xa087b174b193914343717031) = box27689_15_gram116_run0 :=
  box27689_15_gram116_run0_eq

private def box27689_15_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram116_run0 0 0 3 7 (88736687974562) false).map Grid.toRows)
private def box27689_15_gram116_left : Option (Grid 12) := box27689_15_gram116_leftRows.map Grid.ofRows
private theorem box27689_15_gram116_left_eq : splitChild? row27689Orientation.signs box27689_15_gram116_run0 0 0 3 7 (88736687974562) false = box27689_15_gram116_left := by decide +kernel

private def box27689_15_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram116_run0 0 0 3 7 (88736687974562) true).map Grid.toRows)
private def box27689_15_gram116_right : Option (Grid 12) := box27689_15_gram116_rightRows.map Grid.ofRows
private theorem box27689_15_gram116_right_eq : splitChild? row27689Orientation.signs box27689_15_gram116_run0 0 0 3 7 (88736687974562) true = box27689_15_gram116_right := by decide +kernel

private def box27689_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram116_left.bind (run row27689Orientation.signs 2 0x75a3a387))).map Grid.toRows)
private def box27689_15_gram117_run0 : Option (Grid 12) := box27689_15_gram117_run0Rows.map Grid.ofRows
private theorem box27689_15_gram117_run0_eq : (box27689_15_gram116_left.bind (run row27689Orientation.signs 2 0x75a3a387)) = box27689_15_gram117_run0 := by decide +kernel

private theorem box27689_15_gram117_run : box27689_15_gram116_left.bind (run row27689Orientation.signs 2 0x75a3a387) = box27689_15_gram117_run0 :=
  box27689_15_gram117_run0_eq

private def box27689_15_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram117_run0 0 0 1 7 (-40553173015479) false).map Grid.toRows)
private def box27689_15_gram117_left : Option (Grid 12) := box27689_15_gram117_leftRows.map Grid.ofRows
private theorem box27689_15_gram117_left_eq : splitChild? row27689Orientation.signs box27689_15_gram117_run0 0 0 1 7 (-40553173015479) false = box27689_15_gram117_left := by decide +kernel

private def box27689_15_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram117_run0 0 0 1 7 (-40553173015479) true).map Grid.toRows)
private def box27689_15_gram117_right : Option (Grid 12) := box27689_15_gram117_rightRows.map Grid.ofRows
private theorem box27689_15_gram117_right_eq : splitChild? row27689Orientation.signs box27689_15_gram117_run0 0 0 1 7 (-40553173015479) true = box27689_15_gram117_right := by decide +kernel

private def box27689_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram117_left.bind (run row27689Orientation.signs 16 0x52737051503175a3537175a3b17363725371327075a35073b371537182717031))).map Grid.toRows)
private def box27689_15_gram118_run0 : Option (Grid 12) := box27689_15_gram118_run0Rows.map Grid.ofRows
private theorem box27689_15_gram118_run0_eq : (box27689_15_gram117_left.bind (run row27689Orientation.signs 16 0x52737051503175a3537175a3b17363725371327075a35073b371537182717031)) = box27689_15_gram118_run0 := by decide +kernel

private theorem box27689_15_gram118_run : box27689_15_gram117_left.bind (run row27689Orientation.signs 16 0x52737051503175a3537175a3b17363725371327075a35073b371537182717031) = box27689_15_gram118_run0 :=
  box27689_15_gram118_run0_eq

private def box27689_15_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram118_run0 0 0 3 7 (83238407534795) false).map Grid.toRows)
private def box27689_15_gram118_left : Option (Grid 12) := box27689_15_gram118_leftRows.map Grid.ofRows
private theorem box27689_15_gram118_left_eq : splitChild? row27689Orientation.signs box27689_15_gram118_run0 0 0 3 7 (83238407534795) false = box27689_15_gram118_left := by decide +kernel

private def box27689_15_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram118_run0 0 0 3 7 (83238407534795) true).map Grid.toRows)
private def box27689_15_gram118_right : Option (Grid 12) := box27689_15_gram118_rightRows.map Grid.ofRows
private theorem box27689_15_gram118_right_eq : splitChild? row27689Orientation.signs box27689_15_gram118_run0 0 0 3 7 (83238407534795) true = box27689_15_gram118_right := by decide +kernel

private def box27689_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram118_left.bind (run row27689Orientation.signs 32 0x20b6b076b275b765b26575a3b08360838673b5735273807370b2b37263726072b562765286b176b1b781b2815371b26132a063b852b6b576b176617575a3b083b573a273827352732173807386b15371705150318621762132a0b2a8617575a3ba73a2738273b1732173a073b371537170515031762132a0a387617575a3a273b173817361732173a0736352b371537170313270))).map Grid.toRows)
private def box27689_15_gram119_run0 : Option (Grid 12) := box27689_15_gram119_run0Rows.map Grid.ofRows
private theorem box27689_15_gram119_run0_eq : (box27689_15_gram118_left.bind (run row27689Orientation.signs 32 0x20b6b076b275b765b26575a3b08360838673b5735273807370b2b37263726072b562765286b176b1b781b2815371b26132a063b852b6b576b176617575a3b083b573a273827352732173807386b15371705150318621762132a0b2a8617575a3ba73a2738273b1732173a073b371537170515031762132a0a387617575a3a273b173817361732173a0736352b371537170313270)) = box27689_15_gram119_run0 := by decide +kernel

private def box27689_15_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram119_run0.bind (run row27689Orientation.signs 32 0x20b6b076b275b765b26575a3b08360838673b5735273807370b2b37263726072b562765286b176b1b781b2815371b26132a063b852b6b576b176617575a3b083b573a273827352732173807386b1537170515031))).map Grid.toRows)
private def box27689_15_gram119_run32 : Option (Grid 12) := box27689_15_gram119_run32Rows.map Grid.ofRows
private theorem box27689_15_gram119_run32_eq : (box27689_15_gram119_run0.bind (run row27689Orientation.signs 32 0x20b6b076b275b765b26575a3b08360838673b5735273807370b2b37263726072b562765286b176b1b781b2815371b26132a063b852b6b576b176617575a3b083b573a273827352732173807386b1537170515031)) = box27689_15_gram119_run32 := by decide +kernel

private def box27689_15_gram119_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram119_run32.bind (run row27689Orientation.signs 10 0x20b6b076b275b765b26575a3b08360838673b573))).map Grid.toRows)
private def box27689_15_gram119_run64 : Option (Grid 12) := box27689_15_gram119_run64Rows.map Grid.ofRows
private theorem box27689_15_gram119_run64_eq : (box27689_15_gram119_run32.bind (run row27689Orientation.signs 10 0x20b6b076b275b765b26575a3b08360838673b573)) = box27689_15_gram119_run64 := by decide +kernel

private theorem box27689_15_gram119_run : box27689_15_gram118_left.bind (run row27689Orientation.signs 74 0x20b6b076b275b765b26575a3b08360838673b5735273807370b2b37263726072b562765286b176b1b781b2815371b26132a063b852b6b576b176617575a3b083b573a273827352732173807386b15371705150318621762132a0b2a8617575a3ba73a2738273b1732173a073b371537170515031762132a0a387617575a3a273b173817361732173a0736352b371537170313270) = box27689_15_gram119_run64 :=
  run_from_eq row27689Orientation.signs 32 42 0x20b6b076b275b765b26575a3b08360838673b5735273807370b2b37263726072b562765286b176b1b781b2815371b26132a063b852b6b576b176617575a3b083b573a273827352732173807386b15371705150318621762132a0b2a8617575a3ba73a2738273b1732173a073b371537170515031762132a0a387617575a3a273b173817361732173a0736352b371537170313270 box27689_15_gram119_run0_eq (run_from_eq row27689Orientation.signs 32 10 0x20b6b076b275b765b26575a3b08360838673b5735273807370b2b37263726072b562765286b176b1b781b2815371b26132a063b852b6b576b176617575a3b083b573a273827352732173807386b1537170515031 box27689_15_gram119_run32_eq (box27689_15_gram119_run64_eq))

def box27689_15_gram119 : Tree 12 := .close 74 0x20b6b076b275b765b26575a3b08360838673b5735273807370b2b37263726072b562765286b176b1b781b2815371b26132a063b852b6b576b176617575a3b083b573a273827352732173807386b15371705150318621762132a0b2a8617575a3ba73a2738273b1732173a073b371537170515031762132a0a387617575a3a273b173817361732173a0736352b371537170313270
private theorem box27689_15_gram119_checked : box27689_15_gram119.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram118_left = true :=
  Tree.checkToFrom_close_eq box27689_15_gram119_run (by decide +kernel)

private def box27689_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram118_right.bind (run row27689Orientation.signs 32 0x765276b052b670b675a3b0836083b5735273807370b2b0726072b56286b176b1b781b28163715371b2618621762163b8b176617575a38273b173217386b1b781b37153718621762132a0b176617575a3a2738273b1732173a073b7815371762132a0a387617575a3b083a273817361732173a07380736352b371537170313270))).map Grid.toRows)
private def box27689_15_gram120_run0 : Option (Grid 12) := box27689_15_gram120_run0Rows.map Grid.ofRows
private theorem box27689_15_gram120_run0_eq : (box27689_15_gram118_right.bind (run row27689Orientation.signs 32 0x765276b052b670b675a3b0836083b5735273807370b2b0726072b56286b176b1b781b28163715371b2618621762163b8b176617575a38273b173217386b1b781b37153718621762132a0b176617575a3a2738273b1732173a073b7815371762132a0a387617575a3b083a273817361732173a07380736352b371537170313270)) = box27689_15_gram120_run0 := by decide +kernel

private def box27689_15_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram120_run0.bind (run row27689Orientation.signs 32 0x765276b052b670b675a3b0836083b5735273807370b2b0726072b56286b176b1b781b28163715371b2618621762163b8b176617575a38273b173217386b1b781))).map Grid.toRows)
private def box27689_15_gram120_run32 : Option (Grid 12) := box27689_15_gram120_run32Rows.map Grid.ofRows
private theorem box27689_15_gram120_run32_eq : (box27689_15_gram120_run0.bind (run row27689Orientation.signs 32 0x765276b052b670b675a3b0836083b5735273807370b2b0726072b56286b176b1b781b28163715371b2618621762163b8b176617575a38273b173217386b1b781)) = box27689_15_gram120_run32 := by decide +kernel

private theorem box27689_15_gram120_run : box27689_15_gram118_right.bind (run row27689Orientation.signs 64 0x765276b052b670b675a3b0836083b5735273807370b2b0726072b56286b176b1b781b28163715371b2618621762163b8b176617575a38273b173217386b1b781b37153718621762132a0b176617575a3a2738273b1732173a073b7815371762132a0a387617575a3b083a273817361732173a07380736352b371537170313270) = box27689_15_gram120_run32 :=
  run_from_eq row27689Orientation.signs 32 32 0x765276b052b670b675a3b0836083b5735273807370b2b0726072b56286b176b1b781b28163715371b2618621762163b8b176617575a38273b173217386b1b781b37153718621762132a0b176617575a3a2738273b1732173a073b7815371762132a0a387617575a3b083a273817361732173a07380736352b371537170313270 box27689_15_gram120_run0_eq (box27689_15_gram120_run32_eq)

def box27689_15_gram120 : Tree 12 := .close 64 0x765276b052b670b675a3b0836083b5735273807370b2b0726072b56286b176b1b781b28163715371b2618621762163b8b176617575a38273b173217386b1b781b37153718621762132a0b176617575a3a2738273b1732173a073b7815371762132a0a387617575a3b083a273817361732173a07380736352b371537170313270
private theorem box27689_15_gram120_checked : box27689_15_gram120.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram118_right = true :=
  Tree.checkToFrom_close_eq box27689_15_gram120_run (by decide +kernel)

def box27689_15_gram118 : Tree 12 := .split 16 0x52737051503175a3537175a3b17363725371327075a35073b371537182717031 3 7 (83238407534795) box27689_15_gram119 box27689_15_gram120
private theorem box27689_15_gram118_checked : box27689_15_gram118.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram117_left = true :=
  Tree.checkToFrom_split_eq box27689_15_gram118_run box27689_15_gram118_left_eq box27689_15_gram118_right_eq box27689_15_gram119_checked box27689_15_gram120_checked

private def box27689_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram117_right.bind (run row27689Orientation.signs 18 0x807370437381438143718031403181747183438143a7a487817481738073a47184714371))).map Grid.toRows)
private def box27689_15_gram121_run0 : Option (Grid 12) := box27689_15_gram121_run0Rows.map Grid.ofRows
private theorem box27689_15_gram121_run0_eq : (box27689_15_gram117_right.bind (run row27689Orientation.signs 18 0x807370437381438143718031403181747183438143a7a487817481738073a47184714371)) = box27689_15_gram121_run0 := by decide +kernel

private theorem box27689_15_gram121_run : box27689_15_gram117_right.bind (run row27689Orientation.signs 18 0x807370437381438143718031403181747183438143a7a487817481738073a47184714371) = box27689_15_gram121_run0 :=
  box27689_15_gram121_run0_eq

def box27689_15_gram121 : Tree 12 := .close 18 0x807370437381438143718031403181747183438143a7a487817481738073a47184714371
private theorem box27689_15_gram121_checked : box27689_15_gram121.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram117_right = true :=
  Tree.checkToFrom_close_eq box27689_15_gram121_run (by decide +kernel)

def box27689_15_gram117 : Tree 12 := .split 2 0x75a3a387 1 7 (-40553173015479) box27689_15_gram118 box27689_15_gram121
private theorem box27689_15_gram117_checked : box27689_15_gram117.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram116_left = true :=
  Tree.checkToFrom_split_eq box27689_15_gram117_run box27689_15_gram117_left_eq box27689_15_gram117_right_eq box27689_15_gram118_checked box27689_15_gram121_checked

private def box27689_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram116_right.bind (run row27689Orientation.signs 2 0x75a3a387))).map Grid.toRows)
private def box27689_15_gram122_run0 : Option (Grid 12) := box27689_15_gram122_run0Rows.map Grid.ofRows
private theorem box27689_15_gram122_run0_eq : (box27689_15_gram116_right.bind (run row27689Orientation.signs 2 0x75a3a387)) = box27689_15_gram122_run0 := by decide +kernel

private theorem box27689_15_gram122_run : box27689_15_gram116_right.bind (run row27689Orientation.signs 2 0x75a3a387) = box27689_15_gram122_run0 :=
  box27689_15_gram122_run0_eq

private def box27689_15_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram122_run0 0 0 1 7 (-40553173015479) false).map Grid.toRows)
private def box27689_15_gram122_left : Option (Grid 12) := box27689_15_gram122_leftRows.map Grid.ofRows
private theorem box27689_15_gram122_left_eq : splitChild? row27689Orientation.signs box27689_15_gram122_run0 0 0 1 7 (-40553173015479) false = box27689_15_gram122_left := by decide +kernel

private def box27689_15_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram122_run0 0 0 1 7 (-40553173015479) true).map Grid.toRows)
private def box27689_15_gram122_right : Option (Grid 12) := box27689_15_gram122_rightRows.map Grid.ofRows
private theorem box27689_15_gram122_right_eq : splitChild? row27689Orientation.signs box27689_15_gram122_run0 0 0 1 7 (-40553173015479) true = box27689_15_gram122_right := by decide +kernel

private def box27689_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram122_left.bind (run row27689Orientation.signs 9 0x61a5a187b17575a3b5738173537182717031))).map Grid.toRows)
private def box27689_15_gram123_run0 : Option (Grid 12) := box27689_15_gram123_run0Rows.map Grid.ofRows
private theorem box27689_15_gram123_run0_eq : (box27689_15_gram122_left.bind (run row27689Orientation.signs 9 0x61a5a187b17575a3b5738173537182717031)) = box27689_15_gram123_run0 := by decide +kernel

private theorem box27689_15_gram123_run : box27689_15_gram122_left.bind (run row27689Orientation.signs 9 0x61a5a187b17575a3b5738173537182717031) = box27689_15_gram123_run0 :=
  box27689_15_gram123_run0_eq

private def box27689_15_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram123_run0 0 0 3 7 (94234968414329) false).map Grid.toRows)
private def box27689_15_gram123_left : Option (Grid 12) := box27689_15_gram123_leftRows.map Grid.ofRows
private theorem box27689_15_gram123_left_eq : splitChild? row27689Orientation.signs box27689_15_gram123_run0 0 0 3 7 (94234968414329) false = box27689_15_gram123_left := by decide +kernel

private def box27689_15_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram123_run0 0 0 3 7 (94234968414329) true).map Grid.toRows)
private def box27689_15_gram123_right : Option (Grid 12) := box27689_15_gram123_rightRows.map Grid.ofRows
private theorem box27689_15_gram123_right_eq : splitChild? row27689Orientation.signs box27689_15_gram123_run0 0 0 3 7 (94234968414329) true = box27689_15_gram123_right := by decide +kernel

private def box27689_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram123_left.bind (run row27689Orientation.signs 32 0xb076768586b485b460b4b0848573807370b26072763276b1b781b4816481b281647154716371b2617621b49063b8b576b176617575a3b083b173b07286b1b781b3715371b26140318621762132a043a7b176617575a38273b173a073b781a4718471b371762132a021803270a387a187617575a38273b1738173a07380735371437170313270))).map Grid.toRows)
private def box27689_15_gram124_run0 : Option (Grid 12) := box27689_15_gram124_run0Rows.map Grid.ofRows
private theorem box27689_15_gram124_run0_eq : (box27689_15_gram123_left.bind (run row27689Orientation.signs 32 0xb076768586b485b460b4b0848573807370b26072763276b1b781b4816481b281647154716371b2617621b49063b8b576b176617575a3b083b173b07286b1b781b3715371b26140318621762132a043a7b176617575a38273b173a073b781a4718471b371762132a021803270a387a187617575a38273b1738173a07380735371437170313270)) = box27689_15_gram124_run0 := by decide +kernel

private def box27689_15_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram124_run0.bind (run row27689Orientation.signs 32 0xb076768586b485b460b4b0848573807370b26072763276b1b781b4816481b281647154716371b2617621b49063b8b576b176617575a3b083b173b07286b1b781b3715371b261))).map Grid.toRows)
private def box27689_15_gram124_run32 : Option (Grid 12) := box27689_15_gram124_run32Rows.map Grid.ofRows
private theorem box27689_15_gram124_run32_eq : (box27689_15_gram124_run0.bind (run row27689Orientation.signs 32 0xb076768586b485b460b4b0848573807370b26072763276b1b781b4816481b281647154716371b2617621b49063b8b576b176617575a3b083b173b07286b1b781b3715371b261)) = box27689_15_gram124_run32 := by decide +kernel

private def box27689_15_gram124_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram124_run32.bind (run row27689Orientation.signs 3 0xb076768586b4))).map Grid.toRows)
private def box27689_15_gram124_run64 : Option (Grid 12) := box27689_15_gram124_run64Rows.map Grid.ofRows
private theorem box27689_15_gram124_run64_eq : (box27689_15_gram124_run32.bind (run row27689Orientation.signs 3 0xb076768586b4)) = box27689_15_gram124_run64 := by decide +kernel

private theorem box27689_15_gram124_run : box27689_15_gram123_left.bind (run row27689Orientation.signs 67 0xb076768586b485b460b4b0848573807370b26072763276b1b781b4816481b281647154716371b2617621b49063b8b576b176617575a3b083b173b07286b1b781b3715371b26140318621762132a043a7b176617575a38273b173a073b781a4718471b371762132a021803270a387a187617575a38273b1738173a07380735371437170313270) = box27689_15_gram124_run64 :=
  run_from_eq row27689Orientation.signs 32 35 0xb076768586b485b460b4b0848573807370b26072763276b1b781b4816481b281647154716371b2617621b49063b8b576b176617575a3b083b173b07286b1b781b3715371b26140318621762132a043a7b176617575a38273b173a073b781a4718471b371762132a021803270a387a187617575a38273b1738173a07380735371437170313270 box27689_15_gram124_run0_eq (run_from_eq row27689Orientation.signs 32 3 0xb076768586b485b460b4b0848573807370b26072763276b1b781b4816481b281647154716371b2617621b49063b8b576b176617575a3b083b173b07286b1b781b3715371b261 box27689_15_gram124_run32_eq (box27689_15_gram124_run64_eq))

def box27689_15_gram124 : Tree 12 := .close 67 0xb076768586b485b460b4b0848573807370b26072763276b1b781b4816481b281647154716371b2617621b49063b8b576b176617575a3b083b173b07286b1b781b3715371b26140318621762132a043a7b176617575a38273b173a073b781a4718471b371762132a021803270a387a187617575a38273b1738173a07380735371437170313270
private theorem box27689_15_gram124_checked : box27689_15_gram124.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram123_left = true :=
  Tree.checkToFrom_close_eq box27689_15_gram124_run (by decide +kernel)

private def box27689_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram123_right.bind (run row27689Orientation.signs 32 0x10636372607276b1b78132616031762163b8b176617575a386b1b7818671b37153717621b176617575a3b173b7815371762121803270a387617575a38273b17381738073537170313270))).map Grid.toRows)
private def box27689_15_gram125_run0 : Option (Grid 12) := box27689_15_gram125_run0Rows.map Grid.ofRows
private theorem box27689_15_gram125_run0_eq : (box27689_15_gram123_right.bind (run row27689Orientation.signs 32 0x10636372607276b1b78132616031762163b8b176617575a386b1b7818671b37153717621b176617575a3b173b7815371762121803270a387617575a38273b17381738073537170313270)) = box27689_15_gram125_run0 := by decide +kernel

private def box27689_15_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram125_run0.bind (run row27689Orientation.signs 5 0x10636372607276b1b781))).map Grid.toRows)
private def box27689_15_gram125_run32 : Option (Grid 12) := box27689_15_gram125_run32Rows.map Grid.ofRows
private theorem box27689_15_gram125_run32_eq : (box27689_15_gram125_run0.bind (run row27689Orientation.signs 5 0x10636372607276b1b781)) = box27689_15_gram125_run32 := by decide +kernel

private theorem box27689_15_gram125_run : box27689_15_gram123_right.bind (run row27689Orientation.signs 37 0x10636372607276b1b78132616031762163b8b176617575a386b1b7818671b37153717621b176617575a3b173b7815371762121803270a387617575a38273b17381738073537170313270) = box27689_15_gram125_run32 :=
  run_from_eq row27689Orientation.signs 32 5 0x10636372607276b1b78132616031762163b8b176617575a386b1b7818671b37153717621b176617575a3b173b7815371762121803270a387617575a38273b17381738073537170313270 box27689_15_gram125_run0_eq (box27689_15_gram125_run32_eq)

def box27689_15_gram125 : Tree 12 := .close 37 0x10636372607276b1b78132616031762163b8b176617575a386b1b7818671b37153717621b176617575a3b173b7815371762121803270a387617575a38273b17381738073537170313270
private theorem box27689_15_gram125_checked : box27689_15_gram125.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram123_right = true :=
  Tree.checkToFrom_close_eq box27689_15_gram125_run (by decide +kernel)

def box27689_15_gram123 : Tree 12 := .split 9 0x61a5a187b17575a3b5738173537182717031 3 7 (94234968414329) box27689_15_gram124 box27689_15_gram125
private theorem box27689_15_gram123_checked : box27689_15_gram123.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram122_left = true :=
  Tree.checkToFrom_split_eq box27689_15_gram123_run box27689_15_gram123_left_eq box27689_15_gram123_right_eq box27689_15_gram124_checked box27689_15_gram125_checked

private def box27689_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram122_right.bind (run row27689Orientation.signs 14 0x80737043738143818471803143a7a487817481738073a47184714371))).map Grid.toRows)
private def box27689_15_gram126_run0 : Option (Grid 12) := box27689_15_gram126_run0Rows.map Grid.ofRows
private theorem box27689_15_gram126_run0_eq : (box27689_15_gram122_right.bind (run row27689Orientation.signs 14 0x80737043738143818471803143a7a487817481738073a47184714371)) = box27689_15_gram126_run0 := by decide +kernel

private theorem box27689_15_gram126_run : box27689_15_gram122_right.bind (run row27689Orientation.signs 14 0x80737043738143818471803143a7a487817481738073a47184714371) = box27689_15_gram126_run0 :=
  box27689_15_gram126_run0_eq

def box27689_15_gram126 : Tree 12 := .close 14 0x80737043738143818471803143a7a487817481738073a47184714371
private theorem box27689_15_gram126_checked : box27689_15_gram126.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram122_right = true :=
  Tree.checkToFrom_close_eq box27689_15_gram126_run (by decide +kernel)

def box27689_15_gram122 : Tree 12 := .split 2 0x75a3a387 1 7 (-40553173015479) box27689_15_gram123 box27689_15_gram126
private theorem box27689_15_gram122_checked : box27689_15_gram122.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram116_right = true :=
  Tree.checkToFrom_split_eq box27689_15_gram122_run box27689_15_gram122_left_eq box27689_15_gram122_right_eq box27689_15_gram123_checked box27689_15_gram126_checked

def box27689_15_gram116 : Tree 12 := .split 6 0xa087b174b193914343717031 3 7 (88736687974562) box27689_15_gram117 box27689_15_gram122
theorem box27689_15_gram116_checked : box27689_15_gram116.checkToFrom row27689Orientation.signs (fun _ => false) box27689_15_gram104_right = true :=
  Tree.checkToFrom_split_eq box27689_15_gram116_run box27689_15_gram116_left_eq box27689_15_gram116_right_eq box27689_15_gram117_checked box27689_15_gram122_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
