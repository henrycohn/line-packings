module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1166_right.bind (run row27686Orientation.signs 2 0xa0727031))).map Grid.toRows)
private def box27686_13_gram1198_run0 : Option (Grid 12) := box27686_13_gram1198_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1198_run0_eq : (box27686_13_gram1166_right.bind (run row27686Orientation.signs 2 0xa0727031)) = box27686_13_gram1198_run0 := by decide +kernel

private theorem box27686_13_gram1198_run : box27686_13_gram1166_right.bind (run row27686Orientation.signs 2 0xa0727031) = box27686_13_gram1198_run0 :=
  box27686_13_gram1198_run0_eq

private def box27686_13_gram1198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1198_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
private def box27686_13_gram1198_left : Option (Grid 12) := box27686_13_gram1198_leftRows.map Grid.ofRows
private theorem box27686_13_gram1198_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1198_run0 0 0 1 10 (136710626180799) false = box27686_13_gram1198_left := by decide +kernel

private def box27686_13_gram1198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1198_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
private def box27686_13_gram1198_right : Option (Grid 12) := box27686_13_gram1198_rightRows.map Grid.ofRows
private theorem box27686_13_gram1198_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1198_run0 0 0 1 10 (136710626180799) true = box27686_13_gram1198_right := by decide +kernel

private def box27686_13_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1198_left.bind (run row27686Orientation.signs 2 0x54a1a471))).map Grid.toRows)
private def box27686_13_gram1199_run0 : Option (Grid 12) := box27686_13_gram1199_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1199_run0_eq : (box27686_13_gram1198_left.bind (run row27686Orientation.signs 2 0x54a1a471)) = box27686_13_gram1199_run0 := by decide +kernel

private theorem box27686_13_gram1199_run : box27686_13_gram1198_left.bind (run row27686Orientation.signs 2 0x54a1a471) = box27686_13_gram1199_run0 :=
  box27686_13_gram1199_run0_eq

private def box27686_13_gram1199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1199_run0 0 0 3 7 (98555108548923) false).map Grid.toRows)
private def box27686_13_gram1199_left : Option (Grid 12) := box27686_13_gram1199_leftRows.map Grid.ofRows
private theorem box27686_13_gram1199_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1199_run0 0 0 3 7 (98555108548923) false = box27686_13_gram1199_left := by decide +kernel

private def box27686_13_gram1199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1199_run0 0 0 3 7 (98555108548923) true).map Grid.toRows)
private def box27686_13_gram1199_right : Option (Grid 12) := box27686_13_gram1199_rightRows.map Grid.ofRows
private theorem box27686_13_gram1199_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1199_run0 0 0 3 7 (98555108548923) true = box27686_13_gram1199_right := by decide +kernel

private def box27686_13_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1199_left.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_13_gram1200_run0 : Option (Grid 12) := box27686_13_gram1200_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1200_run0_eq : (box27686_13_gram1199_left.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_13_gram1200_run0 := by decide +kernel

private theorem box27686_13_gram1200_run : box27686_13_gram1199_left.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_13_gram1200_run0 :=
  box27686_13_gram1200_run0_eq

private def box27686_13_gram1200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1200_run0 0 0 1 7 (-32215663721436) false).map Grid.toRows)
private def box27686_13_gram1200_left : Option (Grid 12) := box27686_13_gram1200_leftRows.map Grid.ofRows
private theorem box27686_13_gram1200_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1200_run0 0 0 1 7 (-32215663721436) false = box27686_13_gram1200_left := by decide +kernel

private def box27686_13_gram1200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1200_run0 0 0 1 7 (-32215663721436) true).map Grid.toRows)
private def box27686_13_gram1200_right : Option (Grid 12) := box27686_13_gram1200_rightRows.map Grid.ofRows
private theorem box27686_13_gram1200_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1200_run0 0 0 1 7 (-32215663721436) true = box27686_13_gram1200_right := by decide +kernel

private def box27686_13_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1200_left.bind (run row27686Orientation.signs 7 0x403132709143a072607243717031))).map Grid.toRows)
private def box27686_13_gram1201_run0 : Option (Grid 12) := box27686_13_gram1201_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1201_run0_eq : (box27686_13_gram1200_left.bind (run row27686Orientation.signs 7 0x403132709143a072607243717031)) = box27686_13_gram1201_run0 := by decide +kernel

private theorem box27686_13_gram1201_run : box27686_13_gram1200_left.bind (run row27686Orientation.signs 7 0x403132709143a072607243717031) = box27686_13_gram1201_run0 :=
  box27686_13_gram1201_run0_eq

private def box27686_13_gram1201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1201_run0 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram1201_left : Option (Grid 12) := box27686_13_gram1201_leftRows.map Grid.ofRows
private theorem box27686_13_gram1201_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1201_run0 0 0 1 10 (125100074796425) false = box27686_13_gram1201_left := by decide +kernel

private def box27686_13_gram1201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1201_run0 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram1201_right : Option (Grid 12) := box27686_13_gram1201_rightRows.map Grid.ofRows
private theorem box27686_13_gram1201_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1201_run0 0 0 1 10 (125100074796425) true = box27686_13_gram1201_right := by decide +kernel

private def box27686_13_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1201_left.bind (run row27686Orientation.signs 6 0x6320547187a375a1a471a371))).map Grid.toRows)
private def box27686_13_gram1202_run0 : Option (Grid 12) := box27686_13_gram1202_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1202_run0_eq : (box27686_13_gram1201_left.bind (run row27686Orientation.signs 6 0x6320547187a375a1a471a371)) = box27686_13_gram1202_run0 := by decide +kernel

private theorem box27686_13_gram1202_run : box27686_13_gram1201_left.bind (run row27686Orientation.signs 6 0x6320547187a375a1a471a371) = box27686_13_gram1202_run0 :=
  box27686_13_gram1202_run0_eq

private def box27686_13_gram1202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1202_run0 0 0 3 7 (92565173774583) false).map Grid.toRows)
private def box27686_13_gram1202_left : Option (Grid 12) := box27686_13_gram1202_leftRows.map Grid.ofRows
private theorem box27686_13_gram1202_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1202_run0 0 0 3 7 (92565173774583) false = box27686_13_gram1202_left := by decide +kernel

private def box27686_13_gram1202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1202_run0 0 0 3 7 (92565173774583) true).map Grid.toRows)
private def box27686_13_gram1202_right : Option (Grid 12) := box27686_13_gram1202_rightRows.map Grid.ofRows
private theorem box27686_13_gram1202_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1202_run0 0 0 3 7 (92565173774583) true = box27686_13_gram1202_right := by decide +kernel

private def box27686_13_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1202_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637597838573957195418621762182a09840213021a761a5a27380739753a65376539143635284a0327043a732a787a384935273a0738073a3715371437170313270))).map Grid.toRows)
private def box27686_13_gram1203_run0 : Option (Grid 12) := box27686_13_gram1203_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1203_run0_eq : (box27686_13_gram1202_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637597838573957195418621762182a09840213021a761a5a27380739753a65376539143635284a0327043a732a787a384935273a0738073a3715371437170313270)) = box27686_13_gram1203_run0 := by decide +kernel

private def box27686_13_gram1203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1203_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967586756375))).map Grid.toRows)
private def box27686_13_gram1203_run32 : Option (Grid 12) := box27686_13_gram1203_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1203_run32_eq : (box27686_13_gram1203_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967586756375)) = box27686_13_gram1203_run32 := by decide +kernel

private theorem box27686_13_gram1203_run : box27686_13_gram1202_left.bind (run row27686Orientation.signs 39 0x63b996b8b39898b696758675637597838573957195418621762182a09840213021a761a5a27380739753a65376539143635284a0327043a732a787a384935273a0738073a3715371437170313270) = box27686_13_gram1203_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b696758675637597838573957195418621762182a09840213021a761a5a27380739753a65376539143635284a0327043a732a787a384935273a0738073a3715371437170313270 box27686_13_gram1203_run0_eq (box27686_13_gram1203_run32_eq)

def box27686_13_gram1203 : Tree 12 := .close 39 0x63b996b8b39898b696758675637597838573957195418621762182a09840213021a761a5a27380739753a65376539143635284a0327043a732a787a384935273a0738073a3715371437170313270
private theorem box27686_13_gram1203_checked : box27686_13_gram1203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1202_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1203_run (by decide +kernel)

private def box27686_13_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1202_right.bind (run row27686Orientation.signs 32 0x96b898b6967586759783857387a195719541862176219840213021a761a5849381939783a273a65391436352403198a084a03270a940632043a732a7849382735273a07380737653a371537170313270))).map Grid.toRows)
private def box27686_13_gram1204_run0 : Option (Grid 12) := box27686_13_gram1204_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1204_run0_eq : (box27686_13_gram1202_right.bind (run row27686Orientation.signs 32 0x96b898b6967586759783857387a195719541862176219840213021a761a5849381939783a273a65391436352403198a084a03270a940632043a732a7849382735273a07380737653a371537170313270)) = box27686_13_gram1204_run0 := by decide +kernel

private def box27686_13_gram1204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1204_run0.bind (run row27686Orientation.signs 8 0x96b898b6967586759783857387a19571))).map Grid.toRows)
private def box27686_13_gram1204_run32 : Option (Grid 12) := box27686_13_gram1204_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1204_run32_eq : (box27686_13_gram1204_run0.bind (run row27686Orientation.signs 8 0x96b898b6967586759783857387a19571)) = box27686_13_gram1204_run32 := by decide +kernel

private theorem box27686_13_gram1204_run : box27686_13_gram1202_right.bind (run row27686Orientation.signs 40 0x96b898b6967586759783857387a195719541862176219840213021a761a5849381939783a273a65391436352403198a084a03270a940632043a732a7849382735273a07380737653a371537170313270) = box27686_13_gram1204_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x96b898b6967586759783857387a195719541862176219840213021a761a5849381939783a273a65391436352403198a084a03270a940632043a732a7849382735273a07380737653a371537170313270 box27686_13_gram1204_run0_eq (box27686_13_gram1204_run32_eq)

def box27686_13_gram1204 : Tree 12 := .close 40 0x96b898b6967586759783857387a195719541862176219840213021a761a5849381939783a273a65391436352403198a084a03270a940632043a732a7849382735273a07380737653a371537170313270
private theorem box27686_13_gram1204_checked : box27686_13_gram1204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1202_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1204_run (by decide +kernel)

def box27686_13_gram1202 : Tree 12 := .split 6 0x6320547187a375a1a471a371 3 7 (92565173774583) box27686_13_gram1203 box27686_13_gram1204
private theorem box27686_13_gram1202_checked : box27686_13_gram1202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1201_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1202_run box27686_13_gram1202_left_eq box27686_13_gram1202_right_eq box27686_13_gram1203_checked box27686_13_gram1204_checked

private def box27686_13_gram1205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1201_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867587a385a385739753a372954186217621a32198a082a0a94097402130321021a761a5a073807376a29571857154715371a271a621213032a721a761a587a3a27387a175a1a471a371))).map Grid.toRows)
private def box27686_13_gram1205_run0 : Option (Grid 12) := box27686_13_gram1205_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1205_run0_eq : (box27686_13_gram1201_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867587a385a385739753a372954186217621a32198a082a0a94097402130321021a761a5a073807376a29571857154715371a271a621213032a721a761a587a3a27387a175a1a471a371)) = box27686_13_gram1205_run0 := by decide +kernel

private def box27686_13_gram1205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1205_run0.bind (run row27686Orientation.signs 9 0x86b996b898b69675867587a385a385739753))).map Grid.toRows)
private def box27686_13_gram1205_run32 : Option (Grid 12) := box27686_13_gram1205_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1205_run32_eq : (box27686_13_gram1205_run0.bind (run row27686Orientation.signs 9 0x86b996b898b69675867587a385a385739753)) = box27686_13_gram1205_run32 := by decide +kernel

private theorem box27686_13_gram1205_run : box27686_13_gram1201_right.bind (run row27686Orientation.signs 41 0x86b996b898b69675867587a385a385739753a372954186217621a32198a082a0a94097402130321021a761a5a073807376a29571857154715371a271a621213032a721a761a587a3a27387a175a1a471a371) = box27686_13_gram1205_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x86b996b898b69675867587a385a385739753a372954186217621a32198a082a0a94097402130321021a761a5a073807376a29571857154715371a271a621213032a721a761a587a3a27387a175a1a471a371 box27686_13_gram1205_run0_eq (box27686_13_gram1205_run32_eq)

def box27686_13_gram1205 : Tree 12 := .close 41 0x86b996b898b69675867587a385a385739753a372954186217621a32198a082a0a94097402130321021a761a5a073807376a29571857154715371a271a621213032a721a761a587a3a27387a175a1a471a371
private theorem box27686_13_gram1205_checked : box27686_13_gram1205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1201_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1205_run (by decide +kernel)

def box27686_13_gram1201 : Tree 12 := .split 7 0x403132709143a072607243717031 1 10 (125100074796425) box27686_13_gram1202 box27686_13_gram1205
private theorem box27686_13_gram1201_checked : box27686_13_gram1201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1200_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1201_run box27686_13_gram1201_left_eq box27686_13_gram1201_right_eq box27686_13_gram1202_checked box27686_13_gram1205_checked

private def box27686_13_gram1206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1200_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762198402130617587a381738073a372762184a0321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a2735273a3722130321021a7a273975332a097402130a273537195414031327084a743a732a7a0739143a072607287a175a15471a371437176517031))).map Grid.toRows)
private def box27686_13_gram1206_run0 : Option (Grid 12) := box27686_13_gram1206_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1206_run0_eq : (box27686_13_gram1200_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762198402130617587a381738073a372762184a0321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a2735273a3722130321021a7a273975332a097402130a273537195414031327084a743a732a7a0739143a072607287a175a15471a371437176517031)) = box27686_13_gram1206_run0 := by decide +kernel

private def box27686_13_gram1206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1206_run0.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6967563758671762198402130617587a381738073a372762184a0321021a761a587a3a273a0738073a6537653a3726352213063203210))).map Grid.toRows)
private def box27686_13_gram1206_run32 : Option (Grid 12) := box27686_13_gram1206_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1206_run32_eq : (box27686_13_gram1206_run0.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6967563758671762198402130617587a381738073a372762184a0321021a761a587a3a273a0738073a6537653a3726352213063203210)) = box27686_13_gram1206_run32 := by decide +kernel

private theorem box27686_13_gram1206_run : box27686_13_gram1200_right.bind (run row27686Orientation.signs 63 0x63b996b8b39898b6967563758671762198402130617587a381738073a372762184a0321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a2735273a3722130321021a7a273975332a097402130a273537195414031327084a743a732a7a0739143a072607287a175a15471a371437176517031) = box27686_13_gram1206_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x63b996b8b39898b6967563758671762198402130617587a381738073a372762184a0321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a2735273a3722130321021a7a273975332a097402130a273537195414031327084a743a732a7a0739143a072607287a175a15471a371437176517031 box27686_13_gram1206_run0_eq (box27686_13_gram1206_run32_eq)

def box27686_13_gram1206 : Tree 12 := .close 63 0x63b996b8b39898b6967563758671762198402130617587a381738073a372762184a0321021a761a587a3a273a0738073a6537653a372635221306320321021a787a3a2735273a3722130321021a7a273975332a097402130a273537195414031327084a743a732a7a0739143a072607287a175a15471a371437176517031
private theorem box27686_13_gram1206_checked : box27686_13_gram1206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1200_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1206_run (by decide +kernel)

def box27686_13_gram1200 : Tree 12 := .split 2 0x43a7a371 1 7 (-32215663721436) box27686_13_gram1201 box27686_13_gram1206
private theorem box27686_13_gram1200_checked : box27686_13_gram1200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1199_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1200_run box27686_13_gram1200_left_eq box27686_13_gram1200_right_eq box27686_13_gram1201_checked box27686_13_gram1206_checked

private def box27686_13_gram1207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1199_right.bind (run row27686Orientation.signs 8 0x3270213043a732a7a273a37170313270))).map Grid.toRows)
private def box27686_13_gram1207_run0 : Option (Grid 12) := box27686_13_gram1207_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1207_run0_eq : (box27686_13_gram1199_right.bind (run row27686Orientation.signs 8 0x3270213043a732a7a273a37170313270)) = box27686_13_gram1207_run0 := by decide +kernel

private theorem box27686_13_gram1207_run : box27686_13_gram1199_right.bind (run row27686Orientation.signs 8 0x3270213043a732a7a273a37170313270) = box27686_13_gram1207_run0 :=
  box27686_13_gram1207_run0_eq

private def box27686_13_gram1207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1207_run0 0 0 1 7 (-32215663721436) false).map Grid.toRows)
private def box27686_13_gram1207_left : Option (Grid 12) := box27686_13_gram1207_leftRows.map Grid.ofRows
private theorem box27686_13_gram1207_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1207_run0 0 0 1 7 (-32215663721436) false = box27686_13_gram1207_left := by decide +kernel

private def box27686_13_gram1207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1207_run0 0 0 1 7 (-32215663721436) true).map Grid.toRows)
private def box27686_13_gram1207_right : Option (Grid 12) := box27686_13_gram1207_rightRows.map Grid.ofRows
private theorem box27686_13_gram1207_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1207_run0 0 0 1 7 (-32215663721436) true = box27686_13_gram1207_right := by decide +kernel

private def box27686_13_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1207_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762198402130321021a761a587a38073a372a271a62184a02130321021a761a587a3a0738073a372a271a62121306120321021a787a3a3729571a2712130321021a7a27195419740213021a75471a27140313270213084a732a787a39143a072607275a1a371437197317031))).map Grid.toRows)
private def box27686_13_gram1208_run0 : Option (Grid 12) := box27686_13_gram1208_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1208_run0_eq : (box27686_13_gram1207_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762198402130321021a761a587a38073a372a271a62184a02130321021a761a587a3a0738073a372a271a62121306120321021a787a3a3729571a2712130321021a7a27195419740213021a75471a27140313270213084a732a787a39143a072607275a1a371437197317031)) = box27686_13_gram1208_run0 := by decide +kernel

private def box27686_13_gram1208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1208_run0.bind (run row27686Orientation.signs 27 0x86b996b898b696758671762198402130321021a761a587a38073a372a271a62184a02130321021a761a587a3a0738073a372a271a621))).map Grid.toRows)
private def box27686_13_gram1208_run32 : Option (Grid 12) := box27686_13_gram1208_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1208_run32_eq : (box27686_13_gram1208_run0.bind (run row27686Orientation.signs 27 0x86b996b898b696758671762198402130321021a761a587a38073a372a271a62184a02130321021a761a587a3a0738073a372a271a621)) = box27686_13_gram1208_run32 := by decide +kernel

private theorem box27686_13_gram1208_run : box27686_13_gram1207_left.bind (run row27686Orientation.signs 59 0x86b996b898b696758671762198402130321021a761a587a38073a372a271a62184a02130321021a761a587a3a0738073a372a271a62121306120321021a787a3a3729571a2712130321021a7a27195419740213021a75471a27140313270213084a732a787a39143a072607275a1a371437197317031) = box27686_13_gram1208_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x86b996b898b696758671762198402130321021a761a587a38073a372a271a62184a02130321021a761a587a3a0738073a372a271a62121306120321021a787a3a3729571a2712130321021a7a27195419740213021a75471a27140313270213084a732a787a39143a072607275a1a371437197317031 box27686_13_gram1208_run0_eq (box27686_13_gram1208_run32_eq)

def box27686_13_gram1208 : Tree 12 := .close 59 0x86b996b898b696758671762198402130321021a761a587a38073a372a271a62184a02130321021a761a587a3a0738073a372a271a62121306120321021a787a3a3729571a2712130321021a7a27195419740213021a75471a27140313270213084a732a787a39143a072607275a1a371437197317031
private theorem box27686_13_gram1208_checked : box27686_13_gram1208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1207_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1208_run (by decide +kernel)

private def box27686_13_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1207_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_13_gram1209_run0 : Option (Grid 12) := box27686_13_gram1209_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1209_run0_eq : (box27686_13_gram1207_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271)) = box27686_13_gram1209_run0 := by decide +kernel

private theorem box27686_13_gram1209_run : box27686_13_gram1207_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271) = box27686_13_gram1209_run0 :=
  box27686_13_gram1209_run0_eq

def box27686_13_gram1209 : Tree 12 := .close 9 0x312021a7a2712130321032a721a7a371a271
private theorem box27686_13_gram1209_checked : box27686_13_gram1209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1207_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1209_run (by decide +kernel)

def box27686_13_gram1207 : Tree 12 := .split 8 0x3270213043a732a7a273a37170313270 1 7 (-32215663721436) box27686_13_gram1208 box27686_13_gram1209
private theorem box27686_13_gram1207_checked : box27686_13_gram1207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1199_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1207_run box27686_13_gram1207_left_eq box27686_13_gram1207_right_eq box27686_13_gram1208_checked box27686_13_gram1209_checked

def box27686_13_gram1199 : Tree 12 := .split 2 0x54a1a471 3 7 (98555108548923) box27686_13_gram1200 box27686_13_gram1207
private theorem box27686_13_gram1199_checked : box27686_13_gram1199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1198_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1199_run box27686_13_gram1199_left_eq box27686_13_gram1199_right_eq box27686_13_gram1200_checked box27686_13_gram1207_checked

private def box27686_13_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1198_right.bind (run row27686Orientation.signs 7 0x32a0a271213032a7a273a073a371))).map Grid.toRows)
private def box27686_13_gram1210_run0 : Option (Grid 12) := box27686_13_gram1210_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1210_run0_eq : (box27686_13_gram1198_right.bind (run row27686Orientation.signs 7 0x32a0a271213032a7a273a073a371)) = box27686_13_gram1210_run0 := by decide +kernel

private theorem box27686_13_gram1210_run : box27686_13_gram1198_right.bind (run row27686Orientation.signs 7 0x32a0a271213032a7a273a073a371) = box27686_13_gram1210_run0 :=
  box27686_13_gram1210_run0_eq

private def box27686_13_gram1210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1210_run0 0 0 3 7 (98555108548923) false).map Grid.toRows)
private def box27686_13_gram1210_left : Option (Grid 12) := box27686_13_gram1210_leftRows.map Grid.ofRows
private theorem box27686_13_gram1210_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1210_run0 0 0 3 7 (98555108548923) false = box27686_13_gram1210_left := by decide +kernel

private def box27686_13_gram1210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1210_run0 0 0 3 7 (98555108548923) true).map Grid.toRows)
private def box27686_13_gram1210_right : Option (Grid 12) := box27686_13_gram1210_rightRows.map Grid.ofRows
private theorem box27686_13_gram1210_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1210_run0 0 0 3 7 (98555108548923) true = box27686_13_gram1210_right := by decide +kernel

private def box27686_13_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1210_left.bind (run row27686Orientation.signs 13 0x321021a7a273a37232712130321032a721a7a273a37132712130))).map Grid.toRows)
private def box27686_13_gram1211_run0 : Option (Grid 12) := box27686_13_gram1211_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1211_run0_eq : (box27686_13_gram1210_left.bind (run row27686Orientation.signs 13 0x321021a7a273a37232712130321032a721a7a273a37132712130)) = box27686_13_gram1211_run0 := by decide +kernel

private theorem box27686_13_gram1211_run : box27686_13_gram1210_left.bind (run row27686Orientation.signs 13 0x321021a7a273a37232712130321032a721a7a273a37132712130) = box27686_13_gram1211_run0 :=
  box27686_13_gram1211_run0_eq

def box27686_13_gram1211 : Tree 12 := .close 13 0x321021a7a273a37232712130321032a721a7a273a37132712130
private theorem box27686_13_gram1211_checked : box27686_13_gram1211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1210_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1211_run (by decide +kernel)

private def box27686_13_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1210_right.bind (run row27686Orientation.signs 8 0x321021a7a273a3723271213032a7a371))).map Grid.toRows)
private def box27686_13_gram1212_run0 : Option (Grid 12) := box27686_13_gram1212_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1212_run0_eq : (box27686_13_gram1210_right.bind (run row27686Orientation.signs 8 0x321021a7a273a3723271213032a7a371)) = box27686_13_gram1212_run0 := by decide +kernel

private theorem box27686_13_gram1212_run : box27686_13_gram1210_right.bind (run row27686Orientation.signs 8 0x321021a7a273a3723271213032a7a371) = box27686_13_gram1212_run0 :=
  box27686_13_gram1212_run0_eq

def box27686_13_gram1212 : Tree 12 := .close 8 0x321021a7a273a3723271213032a7a371
private theorem box27686_13_gram1212_checked : box27686_13_gram1212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1210_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1212_run (by decide +kernel)

def box27686_13_gram1210 : Tree 12 := .split 7 0x32a0a271213032a7a273a073a371 3 7 (98555108548923) box27686_13_gram1211 box27686_13_gram1212
private theorem box27686_13_gram1210_checked : box27686_13_gram1210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1198_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1210_run box27686_13_gram1210_left_eq box27686_13_gram1210_right_eq box27686_13_gram1211_checked box27686_13_gram1212_checked

def box27686_13_gram1198 : Tree 12 := .split 2 0xa0727031 1 10 (136710626180799) box27686_13_gram1199 box27686_13_gram1210
theorem box27686_13_gram1198_checked : box27686_13_gram1198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1166_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1198_run box27686_13_gram1198_left_eq box27686_13_gram1198_right_eq box27686_13_gram1199_checked box27686_13_gram1210_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
