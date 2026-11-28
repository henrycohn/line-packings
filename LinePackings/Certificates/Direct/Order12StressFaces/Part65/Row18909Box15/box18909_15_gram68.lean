module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

/-! # Gram checks for row 18909 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_15_gram68_run : box18909_15_gram67_left.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram67_left :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram67_left

private def box18909_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram67_left 0 0 1 9 (58270804257926) false).map Grid.toRows)
private def box18909_15_gram68_left : Option (Grid 12) := box18909_15_gram68_leftRows.map Grid.ofRows
private theorem box18909_15_gram68_left_eq : splitChild? row18909Orientation.signs box18909_15_gram67_left 0 0 1 9 (58270804257926) false = box18909_15_gram68_left := by decide +kernel

private def box18909_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram67_left 0 0 1 9 (58270804257926) true).map Grid.toRows)
private def box18909_15_gram68_right : Option (Grid 12) := box18909_15_gram68_rightRows.map Grid.ofRows
private theorem box18909_15_gram68_right_eq : splitChild? row18909Orientation.signs box18909_15_gram67_left 0 0 1 9 (58270804257926) true = box18909_15_gram68_right := by decide +kernel

private theorem box18909_15_gram69_run : box18909_15_gram68_left.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram68_left :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram68_left

private def box18909_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram68_left 0 0 3 9 (-84258631829563) false).map Grid.toRows)
private def box18909_15_gram69_left : Option (Grid 12) := box18909_15_gram69_leftRows.map Grid.ofRows
private theorem box18909_15_gram69_left_eq : splitChild? row18909Orientation.signs box18909_15_gram68_left 0 0 3 9 (-84258631829563) false = box18909_15_gram69_left := by decide +kernel

private def box18909_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram68_left 0 0 3 9 (-84258631829563) true).map Grid.toRows)
private def box18909_15_gram69_right : Option (Grid 12) := box18909_15_gram69_rightRows.map Grid.ofRows
private theorem box18909_15_gram69_right_eq : splitChild? row18909Orientation.signs box18909_15_gram68_left 0 0 3 9 (-84258631829563) true = box18909_15_gram69_right := by decide +kernel

private def box18909_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram69_left.bind (run row18909Orientation.signs 14 0x21532130321021536052213032102153905150316397539143919031))).map Grid.toRows)
private def box18909_15_gram70_run0 : Option (Grid 12) := box18909_15_gram70_run0Rows.map Grid.ofRows
private theorem box18909_15_gram70_run0_eq : (box18909_15_gram69_left.bind (run row18909Orientation.signs 14 0x21532130321021536052213032102153905150316397539143919031)) = box18909_15_gram70_run0 := by decide +kernel

private theorem box18909_15_gram70_run : box18909_15_gram69_left.bind (run row18909Orientation.signs 14 0x21532130321021536052213032102153905150316397539143919031) = box18909_15_gram70_run0 :=
  box18909_15_gram70_run0_eq

private def box18909_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram70_run0 0 0 5 9 (23216709254293) false).map Grid.toRows)
private def box18909_15_gram70_left : Option (Grid 12) := box18909_15_gram70_leftRows.map Grid.ofRows
private theorem box18909_15_gram70_left_eq : splitChild? row18909Orientation.signs box18909_15_gram70_run0 0 0 5 9 (23216709254293) false = box18909_15_gram70_left := by decide +kernel

private def box18909_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram70_run0 0 0 5 9 (23216709254293) true).map Grid.toRows)
private def box18909_15_gram70_right : Option (Grid 12) := box18909_15_gram70_rightRows.map Grid.ofRows
private theorem box18909_15_gram70_right_eq : splitChild? row18909Orientation.signs box18909_15_gram70_run0 0 0 5 9 (23216709254293) true = box18909_15_gram70_right := by decide +kernel

private def box18909_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram70_left.bind (run row18909Orientation.signs 23 0x61956493639565326593619321536392639021303210215360929253814343519051503121303210215354915391))).map Grid.toRows)
private def box18909_15_gram71_run0 : Option (Grid 12) := box18909_15_gram71_run0Rows.map Grid.ofRows
private theorem box18909_15_gram71_run0_eq : (box18909_15_gram70_left.bind (run row18909Orientation.signs 23 0x61956493639565326593619321536392639021303210215360929253814343519051503121303210215354915391)) = box18909_15_gram71_run0 := by decide +kernel

private theorem box18909_15_gram71_run : box18909_15_gram70_left.bind (run row18909Orientation.signs 23 0x61956493639565326593619321536392639021303210215360929253814343519051503121303210215354915391) = box18909_15_gram71_run0 :=
  box18909_15_gram71_run0_eq

private def box18909_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram71_run0 0 0 1 9 (44073588105764) false).map Grid.toRows)
private def box18909_15_gram71_left : Option (Grid 12) := box18909_15_gram71_leftRows.map Grid.ofRows
private theorem box18909_15_gram71_left_eq : splitChild? row18909Orientation.signs box18909_15_gram71_run0 0 0 1 9 (44073588105764) false = box18909_15_gram71_left := by decide +kernel

private def box18909_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram71_run0 0 0 1 9 (44073588105764) true).map Grid.toRows)
private def box18909_15_gram71_right : Option (Grid 12) := box18909_15_gram71_rightRows.map Grid.ofRows
private theorem box18909_15_gram71_right_eq : splitChild? row18909Orientation.signs box18909_15_gram71_run0 0 0 1 9 (44073588105764) true = box18909_15_gram71_right := by decide +kernel

private def box18909_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram71_left.bind (run row18909Orientation.signs 32 0x32103298219892b682b6b2868695819598659853825385326532859182313210b29882b621968695b9659865b26581949253b5626532859121303210b598b2962196b9868695639598658594925365328591823198402130321021969865925381436532405185412130321021968695859461949853925354915391439190518541))).map Grid.toRows)
private def box18909_15_gram72_run0 : Option (Grid 12) := box18909_15_gram72_run0Rows.map Grid.ofRows
private theorem box18909_15_gram72_run0_eq : (box18909_15_gram71_left.bind (run row18909Orientation.signs 32 0x32103298219892b682b6b2868695819598659853825385326532859182313210b29882b621968695b9659865b26581949253b5626532859121303210b598b2962196b9868695639598658594925365328591823198402130321021969865925381436532405185412130321021968695859461949853925354915391439190518541)) = box18909_15_gram72_run0 := by decide +kernel

private def box18909_15_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram72_run0.bind (run row18909Orientation.signs 32 0x32103298219892b682b6b2868695819598659853825385326532859182313210b29882b621968695b9659865b26581949253b5626532859121303210b598b2962196))).map Grid.toRows)
private def box18909_15_gram72_run32 : Option (Grid 12) := box18909_15_gram72_run32Rows.map Grid.ofRows
private theorem box18909_15_gram72_run32_eq : (box18909_15_gram72_run0.bind (run row18909Orientation.signs 32 0x32103298219892b682b6b2868695819598659853825385326532859182313210b29882b621968695b9659865b26581949253b5626532859121303210b598b2962196)) = box18909_15_gram72_run32 := by decide +kernel

private def box18909_15_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram72_run32.bind (run row18909Orientation.signs 1 0x3210))).map Grid.toRows)
private def box18909_15_gram72_run64 : Option (Grid 12) := box18909_15_gram72_run64Rows.map Grid.ofRows
private theorem box18909_15_gram72_run64_eq : (box18909_15_gram72_run32.bind (run row18909Orientation.signs 1 0x3210)) = box18909_15_gram72_run64 := by decide +kernel

private theorem box18909_15_gram72_run : box18909_15_gram71_left.bind (run row18909Orientation.signs 65 0x32103298219892b682b6b2868695819598659853825385326532859182313210b29882b621968695b9659865b26581949253b5626532859121303210b598b2962196b9868695639598658594925365328591823198402130321021969865925381436532405185412130321021968695859461949853925354915391439190518541) = box18909_15_gram72_run64 :=
  run_from_eq row18909Orientation.signs 32 33 0x32103298219892b682b6b2868695819598659853825385326532859182313210b29882b621968695b9659865b26581949253b5626532859121303210b598b2962196b9868695639598658594925365328591823198402130321021969865925381436532405185412130321021968695859461949853925354915391439190518541 box18909_15_gram72_run0_eq (run_from_eq row18909Orientation.signs 32 1 0x32103298219892b682b6b2868695819598659853825385326532859182313210b29882b621968695b9659865b26581949253b5626532859121303210b598b2962196 box18909_15_gram72_run32_eq (box18909_15_gram72_run64_eq))

def box18909_15_gram72 : Tree 12 := .close 65 0x32103298219892b682b6b2868695819598659853825385326532859182313210b29882b621968695b9659865b26581949253b5626532859121303210b598b2962196b9868695639598658594925365328591823198402130321021969865925381436532405185412130321021968695859461949853925354915391439190518541
private theorem box18909_15_gram72_checked : box18909_15_gram72.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram71_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram72_run (by decide +kernel)

private def box18909_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram71_right.bind (run row18909Orientation.signs 9 0x219661959165619492536532539121303210))).map Grid.toRows)
private def box18909_15_gram73_run0 : Option (Grid 12) := box18909_15_gram73_run0Rows.map Grid.ofRows
private theorem box18909_15_gram73_run0_eq : (box18909_15_gram71_right.bind (run row18909Orientation.signs 9 0x219661959165619492536532539121303210)) = box18909_15_gram73_run0 := by decide +kernel

private theorem box18909_15_gram73_run : box18909_15_gram71_right.bind (run row18909Orientation.signs 9 0x219661959165619492536532539121303210) = box18909_15_gram73_run0 :=
  box18909_15_gram73_run0_eq

def box18909_15_gram73 : Tree 12 := .close 9 0x219661959165619492536532539121303210
private theorem box18909_15_gram73_checked : box18909_15_gram73.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram73_run (by decide +kernel)

def box18909_15_gram71 : Tree 12 := .split 23 0x61956493639565326593619321536392639021303210215360929253814343519051503121303210215354915391 1 9 (44073588105764) box18909_15_gram72 box18909_15_gram73
private theorem box18909_15_gram71_checked : box18909_15_gram71.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram70_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram71_run box18909_15_gram71_left_eq box18909_15_gram71_right_eq box18909_15_gram72_checked box18909_15_gram73_checked

private def box18909_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram70_right.bind (run row18909Orientation.signs 8 0x61526532321065932153639021303210))).map Grid.toRows)
private def box18909_15_gram74_run0 : Option (Grid 12) := box18909_15_gram74_run0Rows.map Grid.ofRows
private theorem box18909_15_gram74_run0_eq : (box18909_15_gram70_right.bind (run row18909Orientation.signs 8 0x61526532321065932153639021303210)) = box18909_15_gram74_run0 := by decide +kernel

private theorem box18909_15_gram74_run : box18909_15_gram70_right.bind (run row18909Orientation.signs 8 0x61526532321065932153639021303210) = box18909_15_gram74_run0 :=
  box18909_15_gram74_run0_eq

private def box18909_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram74_run0 0 0 1 9 (44073588105764) false).map Grid.toRows)
private def box18909_15_gram74_left : Option (Grid 12) := box18909_15_gram74_leftRows.map Grid.ofRows
private theorem box18909_15_gram74_left_eq : splitChild? row18909Orientation.signs box18909_15_gram74_run0 0 0 1 9 (44073588105764) false = box18909_15_gram74_left := by decide +kernel

private def box18909_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram74_run0 0 0 1 9 (44073588105764) true).map Grid.toRows)
private def box18909_15_gram74_right : Option (Grid 12) := box18909_15_gram74_rightRows.map Grid.ofRows
private theorem box18909_15_gram74_right_eq : splitChild? row18909Orientation.signs box18909_15_gram74_run0 0 0 1 9 (44073588105764) true = box18909_15_gram74_right := by decide +kernel

private def box18909_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram74_left.bind (run row18909Orientation.signs 32 0x213032102196a1959253a971213032102196a1959253a971a195a97143803210a1956195a97140518541a195a975619475937193215381437591549153914391))).map Grid.toRows)
private def box18909_15_gram75_run0 : Option (Grid 12) := box18909_15_gram75_run0Rows.map Grid.ofRows
private theorem box18909_15_gram75_run0_eq : (box18909_15_gram74_left.bind (run row18909Orientation.signs 32 0x213032102196a1959253a971213032102196a1959253a971a195a97143803210a1956195a97140518541a195a975619475937193215381437591549153914391)) = box18909_15_gram75_run0 := by decide +kernel

private theorem box18909_15_gram75_run : box18909_15_gram74_left.bind (run row18909Orientation.signs 32 0x213032102196a1959253a971213032102196a1959253a971a195a97143803210a1956195a97140518541a195a975619475937193215381437591549153914391) = box18909_15_gram75_run0 :=
  box18909_15_gram75_run0_eq

private def box18909_15_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram75_run0 0 0 3 9 (-93322341808890) false).map Grid.toRows)
private def box18909_15_gram75_left : Option (Grid 12) := box18909_15_gram75_leftRows.map Grid.ofRows
private theorem box18909_15_gram75_left_eq : splitChild? row18909Orientation.signs box18909_15_gram75_run0 0 0 3 9 (-93322341808890) false = box18909_15_gram75_left := by decide +kernel

private def box18909_15_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram75_run0 0 0 3 9 (-93322341808890) true).map Grid.toRows)
private def box18909_15_gram75_right : Option (Grid 12) := box18909_15_gram75_rightRows.map Grid.ofRows
private theorem box18909_15_gram75_right_eq : splitChild? row18909Orientation.signs box18909_15_gram75_run0 0 0 3 9 (-93322341808890) true = box18909_15_gram75_right := by decide +kernel

private def box18909_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram75_left.bind (run row18909Orientation.signs 32 0x65838563865365328591321086ba85a981a9a6b8a8b62196a89586956395986592536532a6918591a971a6712130321086ba85a9a8b621968695a1956195985392536532a891a6918591a971a6719840213032102196a19561959853925365328591a97190518541503121303210639721966395a195719398539253814353914391a971903121303210))).map Grid.toRows)
private def box18909_15_gram76_run0 : Option (Grid 12) := box18909_15_gram76_run0Rows.map Grid.ofRows
private theorem box18909_15_gram76_run0_eq : (box18909_15_gram75_left.bind (run row18909Orientation.signs 32 0x65838563865365328591321086ba85a981a9a6b8a8b62196a89586956395986592536532a6918591a971a6712130321086ba85a9a8b621968695a1956195985392536532a891a6918591a971a6719840213032102196a19561959853925365328591a97190518541503121303210639721966395a195719398539253814353914391a971903121303210)) = box18909_15_gram76_run0 := by decide +kernel

private def box18909_15_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram76_run0.bind (run row18909Orientation.signs 32 0x65838563865365328591321086ba85a981a9a6b8a8b62196a89586956395986592536532a6918591a971a6712130321086ba85a9a8b621968695a1956195985392536532a891a6918591))).map Grid.toRows)
private def box18909_15_gram76_run32 : Option (Grid 12) := box18909_15_gram76_run32Rows.map Grid.ofRows
private theorem box18909_15_gram76_run32_eq : (box18909_15_gram76_run0.bind (run row18909Orientation.signs 32 0x65838563865365328591321086ba85a981a9a6b8a8b62196a89586956395986592536532a6918591a971a6712130321086ba85a9a8b621968695a1956195985392536532a891a6918591)) = box18909_15_gram76_run32 := by decide +kernel

private def box18909_15_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram76_run32.bind (run row18909Orientation.signs 5 0x65838563865365328591))).map Grid.toRows)
private def box18909_15_gram76_run64 : Option (Grid 12) := box18909_15_gram76_run64Rows.map Grid.ofRows
private theorem box18909_15_gram76_run64_eq : (box18909_15_gram76_run32.bind (run row18909Orientation.signs 5 0x65838563865365328591)) = box18909_15_gram76_run64 := by decide +kernel

private theorem box18909_15_gram76_run : box18909_15_gram75_left.bind (run row18909Orientation.signs 69 0x65838563865365328591321086ba85a981a9a6b8a8b62196a89586956395986592536532a6918591a971a6712130321086ba85a9a8b621968695a1956195985392536532a891a6918591a971a6719840213032102196a19561959853925365328591a97190518541503121303210639721966395a195719398539253814353914391a971903121303210) = box18909_15_gram76_run64 :=
  run_from_eq row18909Orientation.signs 32 37 0x65838563865365328591321086ba85a981a9a6b8a8b62196a89586956395986592536532a6918591a971a6712130321086ba85a9a8b621968695a1956195985392536532a891a6918591a971a6719840213032102196a19561959853925365328591a97190518541503121303210639721966395a195719398539253814353914391a971903121303210 box18909_15_gram76_run0_eq (run_from_eq row18909Orientation.signs 32 5 0x65838563865365328591321086ba85a981a9a6b8a8b62196a89586956395986592536532a6918591a971a6712130321086ba85a9a8b621968695a1956195985392536532a891a6918591 box18909_15_gram76_run32_eq (box18909_15_gram76_run64_eq))

def box18909_15_gram76 : Tree 12 := .close 69 0x65838563865365328591321086ba85a981a9a6b8a8b62196a89586956395986592536532a6918591a971a6712130321086ba85a9a8b621968695a1956195985392536532a891a6918591a971a6719840213032102196a19561959853925365328591a97190518541503121303210639721966395a195719398539253814353914391a971903121303210
private theorem box18909_15_gram76_checked : box18909_15_gram76.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram75_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram76_run (by decide +kernel)

private def box18909_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram75_right.bind (run row18909Orientation.signs 32 0x85a9a8b6869561959865a07321536532a691a971a6712130321085a9a8b68695a395a195619521536532a691a971a67121303210a1956195986521536532a97121303210a195a97185412130321086956395a195215381436532438098403210a97190514051503121303210719370939853215353919031))).map Grid.toRows)
private def box18909_15_gram77_run0 : Option (Grid 12) := box18909_15_gram77_run0Rows.map Grid.ofRows
private theorem box18909_15_gram77_run0_eq : (box18909_15_gram75_right.bind (run row18909Orientation.signs 32 0x85a9a8b6869561959865a07321536532a691a971a6712130321085a9a8b68695a395a195619521536532a691a971a67121303210a1956195986521536532a97121303210a195a97185412130321086956395a195215381436532438098403210a97190514051503121303210719370939853215353919031)) = box18909_15_gram77_run0 := by decide +kernel

private def box18909_15_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram77_run0.bind (run row18909Orientation.signs 28 0x85a9a8b6869561959865a07321536532a691a971a6712130321085a9a8b68695a395a195619521536532a691a971a67121303210a1956195))).map Grid.toRows)
private def box18909_15_gram77_run32 : Option (Grid 12) := box18909_15_gram77_run32Rows.map Grid.ofRows
private theorem box18909_15_gram77_run32_eq : (box18909_15_gram77_run0.bind (run row18909Orientation.signs 28 0x85a9a8b6869561959865a07321536532a691a971a6712130321085a9a8b68695a395a195619521536532a691a971a67121303210a1956195)) = box18909_15_gram77_run32 := by decide +kernel

private theorem box18909_15_gram77_run : box18909_15_gram75_right.bind (run row18909Orientation.signs 60 0x85a9a8b6869561959865a07321536532a691a971a6712130321085a9a8b68695a395a195619521536532a691a971a67121303210a1956195986521536532a97121303210a195a97185412130321086956395a195215381436532438098403210a97190514051503121303210719370939853215353919031) = box18909_15_gram77_run32 :=
  run_from_eq row18909Orientation.signs 32 28 0x85a9a8b6869561959865a07321536532a691a971a6712130321085a9a8b68695a395a195619521536532a691a971a67121303210a1956195986521536532a97121303210a195a97185412130321086956395a195215381436532438098403210a97190514051503121303210719370939853215353919031 box18909_15_gram77_run0_eq (box18909_15_gram77_run32_eq)

private def box18909_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram77_run32 0 0 5 9 (31461367455231) false).map Grid.toRows)
private def box18909_15_gram77_left : Option (Grid 12) := box18909_15_gram77_leftRows.map Grid.ofRows
private theorem box18909_15_gram77_left_eq : splitChild? row18909Orientation.signs box18909_15_gram77_run32 0 0 5 9 (31461367455231) false = box18909_15_gram77_left := by decide +kernel

private def box18909_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram77_run32 0 0 5 9 (31461367455231) true).map Grid.toRows)
private def box18909_15_gram77_right : Option (Grid 12) := box18909_15_gram77_rightRows.map Grid.ofRows
private theorem box18909_15_gram77_right_eq : splitChild? row18909Orientation.signs box18909_15_gram77_run32 0 0 5 9 (31461367455231) true = box18909_15_gram77_right := by decide +kernel

private def box18909_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram77_left.bind (run row18909Orientation.signs 30 0xa198a8b6a6958695a19598656583985365328591a971a671321086ba85a9a8b62196a89586956395a1956195986592536532a69185915391a6713210))).map Grid.toRows)
private def box18909_15_gram78_run0 : Option (Grid 12) := box18909_15_gram78_run0Rows.map Grid.ofRows
private theorem box18909_15_gram78_run0_eq : (box18909_15_gram77_left.bind (run row18909Orientation.signs 30 0xa198a8b6a6958695a19598656583985365328591a971a671321086ba85a9a8b62196a89586956395a1956195986592536532a69185915391a6713210)) = box18909_15_gram78_run0 := by decide +kernel

private theorem box18909_15_gram78_run : box18909_15_gram77_left.bind (run row18909Orientation.signs 30 0xa198a8b6a6958695a19598656583985365328591a971a671321086ba85a9a8b62196a89586956395a1956195986592536532a69185915391a6713210) = box18909_15_gram78_run0 :=
  box18909_15_gram78_run0_eq

def box18909_15_gram78 : Tree 12 := .close 30 0xa198a8b6a6958695a19598656583985365328591a971a671321086ba85a9a8b62196a89586956395a1956195986592536532a69185915391a6713210
private theorem box18909_15_gram78_checked : box18909_15_gram78.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram77_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram78_run (by decide +kernel)

private def box18909_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram77_right.bind (run row18909Orientation.signs 32 0x8163617276a1a680a8602130321086ba81a9a6b8a8b67296a89586956395a195619598657293a0739253215365326032a691a971a671a0718541603198402130321085a9a8b68695a3956395a195619598658594709321536532a69154915391a671905121303210))).map Grid.toRows)
private def box18909_15_gram79_run0 : Option (Grid 12) := box18909_15_gram79_run0Rows.map Grid.ofRows
private theorem box18909_15_gram79_run0_eq : (box18909_15_gram77_right.bind (run row18909Orientation.signs 32 0x8163617276a1a680a8602130321086ba81a9a6b8a8b67296a89586956395a195619598657293a0739253215365326032a691a971a671a0718541603198402130321085a9a8b68695a3956395a195619598658594709321536532a69154915391a671905121303210)) = box18909_15_gram79_run0 := by decide +kernel

private def box18909_15_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram79_run0.bind (run row18909Orientation.signs 20 0x8163617276a1a680a8602130321086ba81a9a6b8a8b67296a89586956395a195619598657293a073))).map Grid.toRows)
private def box18909_15_gram79_run32 : Option (Grid 12) := box18909_15_gram79_run32Rows.map Grid.ofRows
private theorem box18909_15_gram79_run32_eq : (box18909_15_gram79_run0.bind (run row18909Orientation.signs 20 0x8163617276a1a680a8602130321086ba81a9a6b8a8b67296a89586956395a195619598657293a073)) = box18909_15_gram79_run32 := by decide +kernel

private theorem box18909_15_gram79_run : box18909_15_gram77_right.bind (run row18909Orientation.signs 52 0x8163617276a1a680a8602130321086ba81a9a6b8a8b67296a89586956395a195619598657293a0739253215365326032a691a971a671a0718541603198402130321085a9a8b68695a3956395a195619598658594709321536532a69154915391a671905121303210) = box18909_15_gram79_run32 :=
  run_from_eq row18909Orientation.signs 32 20 0x8163617276a1a680a8602130321086ba81a9a6b8a8b67296a89586956395a195619598657293a0739253215365326032a691a971a671a0718541603198402130321085a9a8b68695a3956395a195619598658594709321536532a69154915391a671905121303210 box18909_15_gram79_run0_eq (box18909_15_gram79_run32_eq)

def box18909_15_gram79 : Tree 12 := .close 52 0x8163617276a1a680a8602130321086ba81a9a6b8a8b67296a89586956395a195619598657293a0739253215365326032a691a971a671a0718541603198402130321085a9a8b68695a3956395a195619598658594709321536532a69154915391a671905121303210
private theorem box18909_15_gram79_checked : box18909_15_gram79.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram77_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram79_run (by decide +kernel)

def box18909_15_gram77 : Tree 12 := .split 60 0x85a9a8b6869561959865a07321536532a691a971a6712130321085a9a8b68695a395a195619521536532a691a971a67121303210a1956195986521536532a97121303210a195a97185412130321086956395a195215381436532438098403210a97190514051503121303210719370939853215353919031 5 9 (31461367455231) box18909_15_gram78 box18909_15_gram79
private theorem box18909_15_gram77_checked : box18909_15_gram77.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram75_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram77_run box18909_15_gram77_left_eq box18909_15_gram77_right_eq box18909_15_gram78_checked box18909_15_gram79_checked

def box18909_15_gram75 : Tree 12 := .split 32 0x213032102196a1959253a971213032102196a1959253a971a195a97143803210a1956195a97140518541a195a975619475937193215381437591549153914391 3 9 (-93322341808890) box18909_15_gram76 box18909_15_gram77
private theorem box18909_15_gram75_checked : box18909_15_gram75.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram74_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram75_run box18909_15_gram75_left_eq box18909_15_gram75_right_eq box18909_15_gram76_checked box18909_15_gram77_checked

private def box18909_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram74_right.bind (run row18909Orientation.signs 9 0x312021966195619464539253549153914391))).map Grid.toRows)
private def box18909_15_gram80_run0 : Option (Grid 12) := box18909_15_gram80_run0Rows.map Grid.ofRows
private theorem box18909_15_gram80_run0_eq : (box18909_15_gram74_right.bind (run row18909Orientation.signs 9 0x312021966195619464539253549153914391)) = box18909_15_gram80_run0 := by decide +kernel

private theorem box18909_15_gram80_run : box18909_15_gram74_right.bind (run row18909Orientation.signs 9 0x312021966195619464539253549153914391) = box18909_15_gram80_run0 :=
  box18909_15_gram80_run0_eq

def box18909_15_gram80 : Tree 12 := .close 9 0x312021966195619464539253549153914391
private theorem box18909_15_gram80_checked : box18909_15_gram80.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram74_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram80_run (by decide +kernel)

def box18909_15_gram74 : Tree 12 := .split 8 0x61526532321065932153639021303210 1 9 (44073588105764) box18909_15_gram75 box18909_15_gram80
private theorem box18909_15_gram74_checked : box18909_15_gram74.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram70_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram74_run box18909_15_gram74_left_eq box18909_15_gram74_right_eq box18909_15_gram75_checked box18909_15_gram80_checked

def box18909_15_gram70 : Tree 12 := .split 14 0x21532130321021536052213032102153905150316397539143919031 5 9 (23216709254293) box18909_15_gram71 box18909_15_gram74
private theorem box18909_15_gram70_checked : box18909_15_gram70.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram69_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram70_run box18909_15_gram70_left_eq box18909_15_gram70_right_eq box18909_15_gram71_checked box18909_15_gram74_checked

private def box18909_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram69_right.bind (run row18909Orientation.signs 8 0x21532130321021532130321021532130))).map Grid.toRows)
private def box18909_15_gram81_run0 : Option (Grid 12) := box18909_15_gram81_run0Rows.map Grid.ofRows
private theorem box18909_15_gram81_run0_eq : (box18909_15_gram69_right.bind (run row18909Orientation.signs 8 0x21532130321021532130321021532130)) = box18909_15_gram81_run0 := by decide +kernel

private theorem box18909_15_gram81_run : box18909_15_gram69_right.bind (run row18909Orientation.signs 8 0x21532130321021532130321021532130) = box18909_15_gram81_run0 :=
  box18909_15_gram81_run0_eq

private def box18909_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram81_run0 0 0 5 9 (23216709254293) false).map Grid.toRows)
private def box18909_15_gram81_left : Option (Grid 12) := box18909_15_gram81_leftRows.map Grid.ofRows
private theorem box18909_15_gram81_left_eq : splitChild? row18909Orientation.signs box18909_15_gram81_run0 0 0 5 9 (23216709254293) false = box18909_15_gram81_left := by decide +kernel

private def box18909_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram81_run0 0 0 5 9 (23216709254293) true).map Grid.toRows)
private def box18909_15_gram81_right : Option (Grid 12) := box18909_15_gram81_rightRows.map Grid.ofRows
private theorem box18909_15_gram81_right_eq : splitChild? row18909Orientation.signs box18909_15_gram81_run0 0 0 5 9 (23216709254293) true = box18909_15_gram81_right := by decide +kernel

private def box18909_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram81_left.bind (run row18909Orientation.signs 20 0x76936193639263903210925321536092213032109253215390515031213032102153539121303210))).map Grid.toRows)
private def box18909_15_gram82_run0 : Option (Grid 12) := box18909_15_gram82_run0Rows.map Grid.ofRows
private theorem box18909_15_gram82_run0_eq : (box18909_15_gram81_left.bind (run row18909Orientation.signs 20 0x76936193639263903210925321536092213032109253215390515031213032102153539121303210)) = box18909_15_gram82_run0 := by decide +kernel

private theorem box18909_15_gram82_run : box18909_15_gram81_left.bind (run row18909Orientation.signs 20 0x76936193639263903210925321536092213032109253215390515031213032102153539121303210) = box18909_15_gram82_run0 :=
  box18909_15_gram82_run0_eq

private def box18909_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram82_run0 0 0 1 9 (44073588105764) false).map Grid.toRows)
private def box18909_15_gram82_left : Option (Grid 12) := box18909_15_gram82_leftRows.map Grid.ofRows
private theorem box18909_15_gram82_left_eq : splitChild? row18909Orientation.signs box18909_15_gram82_run0 0 0 1 9 (44073588105764) false = box18909_15_gram82_left := by decide +kernel

private def box18909_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram82_run0 0 0 1 9 (44073588105764) true).map Grid.toRows)
private def box18909_15_gram82_right : Option (Grid 12) := box18909_15_gram82_rightRows.map Grid.ofRows
private theorem box18909_15_gram82_right_eq : splitChild? row18909Orientation.signs box18909_15_gram82_run0 0 0 1 9 (44073588105764) true = box18909_15_gram82_right := by decide +kernel

private def box18909_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram82_left.bind (run row18909Orientation.signs 32 0x21966195925365322130321021966195869492536532213032102196649561959253653264912130321021966395619592536532213032102196619592536532854121303210219661958194985392536532659198402130321021536172769190514051503121303210729661947293719392537253215354915391))).map Grid.toRows)
private def box18909_15_gram83_run0 : Option (Grid 12) := box18909_15_gram83_run0Rows.map Grid.ofRows
private theorem box18909_15_gram83_run0_eq : (box18909_15_gram82_left.bind (run row18909Orientation.signs 32 0x21966195925365322130321021966195869492536532213032102196649561959253653264912130321021966395619592536532213032102196619592536532854121303210219661958194985392536532659198402130321021536172769190514051503121303210729661947293719392537253215354915391)) = box18909_15_gram83_run0 := by decide +kernel

private def box18909_15_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram83_run0.bind (run row18909Orientation.signs 30 0x219661959253653221303210219661958694925365322130321021966495619592536532649121303210219663956195925365322130321021966195))).map Grid.toRows)
private def box18909_15_gram83_run32 : Option (Grid 12) := box18909_15_gram83_run32Rows.map Grid.ofRows
private theorem box18909_15_gram83_run32_eq : (box18909_15_gram83_run0.bind (run row18909Orientation.signs 30 0x219661959253653221303210219661958694925365322130321021966495619592536532649121303210219663956195925365322130321021966195)) = box18909_15_gram83_run32 := by decide +kernel

private theorem box18909_15_gram83_run : box18909_15_gram82_left.bind (run row18909Orientation.signs 62 0x21966195925365322130321021966195869492536532213032102196649561959253653264912130321021966395619592536532213032102196619592536532854121303210219661958194985392536532659198402130321021536172769190514051503121303210729661947293719392537253215354915391) = box18909_15_gram83_run32 :=
  run_from_eq row18909Orientation.signs 32 30 0x21966195925365322130321021966195869492536532213032102196649561959253653264912130321021966395619592536532213032102196619592536532854121303210219661958194985392536532659198402130321021536172769190514051503121303210729661947293719392537253215354915391 box18909_15_gram83_run0_eq (box18909_15_gram83_run32_eq)

private def box18909_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram83_run32 0 0 3 9 (-75194921850236) false).map Grid.toRows)
private def box18909_15_gram83_left : Option (Grid 12) := box18909_15_gram83_leftRows.map Grid.ofRows
private theorem box18909_15_gram83_left_eq : splitChild? row18909Orientation.signs box18909_15_gram83_run32 0 0 3 9 (-75194921850236) false = box18909_15_gram83_left := by decide +kernel

private def box18909_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram83_run32 0 0 3 9 (-75194921850236) true).map Grid.toRows)
private def box18909_15_gram83_right : Option (Grid 12) := box18909_15_gram83_rightRows.map Grid.ofRows
private theorem box18909_15_gram83_right_eq : splitChild? row18909Orientation.signs box18909_15_gram83_run32 0 0 3 9 (-75194921850236) true = box18909_15_gram83_right := by decide +kernel

private def box18909_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram83_left.bind (run row18909Orientation.signs 32 0x986585939853853265328231321085b982b621968695b9659865b265859485939253b562653221303210b598b2962196b98686956395986585949853925365328541984021303210639721968695639561958594985392538143653253914391903121303210))).map Grid.toRows)
private def box18909_15_gram84_run0 : Option (Grid 12) := box18909_15_gram84_run0Rows.map Grid.ofRows
private theorem box18909_15_gram84_run0_eq : (box18909_15_gram83_left.bind (run row18909Orientation.signs 32 0x986585939853853265328231321085b982b621968695b9659865b265859485939253b562653221303210b598b2962196b98686956395986585949853925365328541984021303210639721968695639561958594985392538143653253914391903121303210)) = box18909_15_gram84_run0 := by decide +kernel

private def box18909_15_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram84_run0.bind (run row18909Orientation.signs 19 0x986585939853853265328231321085b982b621968695b9659865b265859485939253b5626532))).map Grid.toRows)
private def box18909_15_gram84_run32 : Option (Grid 12) := box18909_15_gram84_run32Rows.map Grid.ofRows
private theorem box18909_15_gram84_run32_eq : (box18909_15_gram84_run0.bind (run row18909Orientation.signs 19 0x986585939853853265328231321085b982b621968695b9659865b265859485939253b5626532)) = box18909_15_gram84_run32 := by decide +kernel

private theorem box18909_15_gram84_run : box18909_15_gram83_left.bind (run row18909Orientation.signs 51 0x986585939853853265328231321085b982b621968695b9659865b265859485939253b562653221303210b598b2962196b98686956395986585949853925365328541984021303210639721968695639561958594985392538143653253914391903121303210) = box18909_15_gram84_run32 :=
  run_from_eq row18909Orientation.signs 32 19 0x986585939853853265328231321085b982b621968695b9659865b265859485939253b562653221303210b598b2962196b98686956395986585949853925365328541984021303210639721968695639561958594985392538143653253914391903121303210 box18909_15_gram84_run0_eq (box18909_15_gram84_run32_eq)

def box18909_15_gram84 : Tree 12 := .close 51 0x986585939853853265328231321085b982b621968695b9659865b265859485939253b562653221303210b598b2962196b98686956395986585949853925365328541984021303210639721968695639561958594985392538143653253914391903121303210
private theorem box18909_15_gram84_checked : box18909_15_gram84.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram83_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram84_run (by decide +kernel)

private def box18909_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram83_right.bind (run row18909Orientation.signs 26 0x92868695986598538532859182318132854182312130321082968695859481949853925321536532984021303210215353919031))).map Grid.toRows)
private def box18909_15_gram85_run0 : Option (Grid 12) := box18909_15_gram85_run0Rows.map Grid.ofRows
private theorem box18909_15_gram85_run0_eq : (box18909_15_gram83_right.bind (run row18909Orientation.signs 26 0x92868695986598538532859182318132854182312130321082968695859481949853925321536532984021303210215353919031)) = box18909_15_gram85_run0 := by decide +kernel

private theorem box18909_15_gram85_run : box18909_15_gram83_right.bind (run row18909Orientation.signs 26 0x92868695986598538532859182318132854182312130321082968695859481949853925321536532984021303210215353919031) = box18909_15_gram85_run0 :=
  box18909_15_gram85_run0_eq

def box18909_15_gram85 : Tree 12 := .close 26 0x92868695986598538532859182318132854182312130321082968695859481949853925321536532984021303210215353919031
private theorem box18909_15_gram85_checked : box18909_15_gram85.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram83_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram85_run (by decide +kernel)

def box18909_15_gram83 : Tree 12 := .split 62 0x21966195925365322130321021966195869492536532213032102196649561959253653264912130321021966395619592536532213032102196619592536532854121303210219661958194985392536532659198402130321021536172769190514051503121303210729661947293719392537253215354915391 3 9 (-75194921850236) box18909_15_gram84 box18909_15_gram85
private theorem box18909_15_gram83_checked : box18909_15_gram83.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram82_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram83_run box18909_15_gram83_left_eq box18909_15_gram83_right_eq box18909_15_gram84_checked box18909_15_gram85_checked

private def box18909_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram82_right.bind (run row18909Orientation.signs 25 0x1063635261526052653265916391321021966194649363926172769143914351503161947293719361939253725354915391))).map Grid.toRows)
private def box18909_15_gram86_run0 : Option (Grid 12) := box18909_15_gram86_run0Rows.map Grid.ofRows
private theorem box18909_15_gram86_run0_eq : (box18909_15_gram82_right.bind (run row18909Orientation.signs 25 0x1063635261526052653265916391321021966194649363926172769143914351503161947293719361939253725354915391)) = box18909_15_gram86_run0 := by decide +kernel

private theorem box18909_15_gram86_run : box18909_15_gram82_right.bind (run row18909Orientation.signs 25 0x1063635261526052653265916391321021966194649363926172769143914351503161947293719361939253725354915391) = box18909_15_gram86_run0 :=
  box18909_15_gram86_run0_eq

def box18909_15_gram86 : Tree 12 := .close 25 0x1063635261526052653265916391321021966194649363926172769143914351503161947293719361939253725354915391
private theorem box18909_15_gram86_checked : box18909_15_gram86.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram82_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram86_run (by decide +kernel)

def box18909_15_gram82 : Tree 12 := .split 20 0x76936193639263903210925321536092213032109253215390515031213032102153539121303210 1 9 (44073588105764) box18909_15_gram83 box18909_15_gram86
private theorem box18909_15_gram82_checked : box18909_15_gram82.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram81_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram82_run box18909_15_gram82_left_eq box18909_15_gram82_right_eq box18909_15_gram83_checked box18909_15_gram86_checked

private def box18909_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram81_right.bind (run row18909Orientation.signs 2 0x63909051))).map Grid.toRows)
private def box18909_15_gram87_run0 : Option (Grid 12) := box18909_15_gram87_run0Rows.map Grid.ofRows
private theorem box18909_15_gram87_run0_eq : (box18909_15_gram81_right.bind (run row18909Orientation.signs 2 0x63909051)) = box18909_15_gram87_run0 := by decide +kernel

private theorem box18909_15_gram87_run : box18909_15_gram81_right.bind (run row18909Orientation.signs 2 0x63909051) = box18909_15_gram87_run0 :=
  box18909_15_gram87_run0_eq

private def box18909_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram87_run0 0 0 1 9 (44073588105764) false).map Grid.toRows)
private def box18909_15_gram87_left : Option (Grid 12) := box18909_15_gram87_leftRows.map Grid.ofRows
private theorem box18909_15_gram87_left_eq : splitChild? row18909Orientation.signs box18909_15_gram87_run0 0 0 1 9 (44073588105764) false = box18909_15_gram87_left := by decide +kernel

private def box18909_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram87_run0 0 0 1 9 (44073588105764) true).map Grid.toRows)
private def box18909_15_gram87_right : Option (Grid 12) := box18909_15_gram87_rightRows.map Grid.ofRows
private theorem box18909_15_gram87_right_eq : splitChild? row18909Orientation.signs box18909_15_gram87_run0 0 0 1 9 (44073588105764) true = box18909_15_gram87_right := by decide +kernel

private def box18909_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram87_left.bind (run row18909Orientation.signs 31 0x8694649564916195653298402130321021534051854150212130321021538143639261526532435190515031213032106194659392532153549153914391))).map Grid.toRows)
private def box18909_15_gram88_run0 : Option (Grid 12) := box18909_15_gram88_run0Rows.map Grid.ofRows
private theorem box18909_15_gram88_run0_eq : (box18909_15_gram87_left.bind (run row18909Orientation.signs 31 0x8694649564916195653298402130321021534051854150212130321021538143639261526532435190515031213032106194659392532153549153914391)) = box18909_15_gram88_run0 := by decide +kernel

private theorem box18909_15_gram88_run : box18909_15_gram87_left.bind (run row18909Orientation.signs 31 0x8694649564916195653298402130321021534051854150212130321021538143639261526532435190515031213032106194659392532153549153914391) = box18909_15_gram88_run0 :=
  box18909_15_gram88_run0_eq

private def box18909_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram88_run0 0 0 3 9 (-75194921850236) false).map Grid.toRows)
private def box18909_15_gram88_left : Option (Grid 12) := box18909_15_gram88_leftRows.map Grid.ofRows
private theorem box18909_15_gram88_left_eq : splitChild? row18909Orientation.signs box18909_15_gram88_run0 0 0 3 9 (-75194921850236) false = box18909_15_gram88_left := by decide +kernel

private def box18909_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram88_run0 0 0 3 9 (-75194921850236) true).map Grid.toRows)
private def box18909_15_gram88_right : Option (Grid 12) := box18909_15_gram88_rightRows.map Grid.ofRows
private theorem box18909_15_gram88_right_eq : splitChild? row18909Orientation.signs box18909_15_gram88_run0 0 0 3 9 (-75194921850236) true = box18909_15_gram88_right := by decide +kernel

private def box18909_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram88_left.bind (run row18909Orientation.signs 27 0x105250424280829642969853865392538532425185413210829621538132823198402130321082969853925321538143539143919031))).map Grid.toRows)
private def box18909_15_gram89_run0 : Option (Grid 12) := box18909_15_gram89_run0Rows.map Grid.ofRows
private theorem box18909_15_gram89_run0_eq : (box18909_15_gram88_left.bind (run row18909Orientation.signs 27 0x105250424280829642969853865392538532425185413210829621538132823198402130321082969853925321538143539143919031)) = box18909_15_gram89_run0 := by decide +kernel

private theorem box18909_15_gram89_run : box18909_15_gram88_left.bind (run row18909Orientation.signs 27 0x105250424280829642969853865392538532425185413210829621538132823198402130321082969853925321538143539143919031) = box18909_15_gram89_run0 :=
  box18909_15_gram89_run0_eq

def box18909_15_gram89 : Tree 12 := .close 27 0x105250424280829642969853865392538532425185413210829621538132823198402130321082969853925321538143539143919031
private theorem box18909_15_gram89_checked : box18909_15_gram89.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram88_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram89_run (by decide +kernel)

private def box18909_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram88_right.bind (run row18909Orientation.signs 25 0x9283985398628532863182312130321082966395925321539832653282312130321082968695859498539253215353913210))).map Grid.toRows)
private def box18909_15_gram90_run0 : Option (Grid 12) := box18909_15_gram90_run0Rows.map Grid.ofRows
private theorem box18909_15_gram90_run0_eq : (box18909_15_gram88_right.bind (run row18909Orientation.signs 25 0x9283985398628532863182312130321082966395925321539832653282312130321082968695859498539253215353913210)) = box18909_15_gram90_run0 := by decide +kernel

private theorem box18909_15_gram90_run : box18909_15_gram88_right.bind (run row18909Orientation.signs 25 0x9283985398628532863182312130321082966395925321539832653282312130321082968695859498539253215353913210) = box18909_15_gram90_run0 :=
  box18909_15_gram90_run0_eq

def box18909_15_gram90 : Tree 12 := .close 25 0x9283985398628532863182312130321082966395925321539832653282312130321082968695859498539253215353913210
private theorem box18909_15_gram90_checked : box18909_15_gram90.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram88_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram90_run (by decide +kernel)

def box18909_15_gram88 : Tree 12 := .split 31 0x8694649564916195653298402130321021534051854150212130321021538143639261526532435190515031213032106194659392532153549153914391 3 9 (-75194921850236) box18909_15_gram89 box18909_15_gram90
private theorem box18909_15_gram88_checked : box18909_15_gram88.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram87_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram88_run box18909_15_gram88_left_eq box18909_15_gram88_right_eq box18909_15_gram89_checked box18909_15_gram90_checked

private def box18909_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram87_right.bind (run row18909Orientation.signs 19 0x3120219661956194645361526532639161946593649363924391639043959253549153919051))).map Grid.toRows)
private def box18909_15_gram91_run0 : Option (Grid 12) := box18909_15_gram91_run0Rows.map Grid.ofRows
private theorem box18909_15_gram91_run0_eq : (box18909_15_gram87_right.bind (run row18909Orientation.signs 19 0x3120219661956194645361526532639161946593649363924391639043959253549153919051)) = box18909_15_gram91_run0 := by decide +kernel

private theorem box18909_15_gram91_run : box18909_15_gram87_right.bind (run row18909Orientation.signs 19 0x3120219661956194645361526532639161946593649363924391639043959253549153919051) = box18909_15_gram91_run0 :=
  box18909_15_gram91_run0_eq

def box18909_15_gram91 : Tree 12 := .close 19 0x3120219661956194645361526532639161946593649363924391639043959253549153919051
private theorem box18909_15_gram91_checked : box18909_15_gram91.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram87_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram91_run (by decide +kernel)

def box18909_15_gram87 : Tree 12 := .split 2 0x63909051 1 9 (44073588105764) box18909_15_gram88 box18909_15_gram91
private theorem box18909_15_gram87_checked : box18909_15_gram87.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram81_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram87_run box18909_15_gram87_left_eq box18909_15_gram87_right_eq box18909_15_gram88_checked box18909_15_gram91_checked

def box18909_15_gram81 : Tree 12 := .split 8 0x21532130321021532130321021532130 5 9 (23216709254293) box18909_15_gram82 box18909_15_gram87
private theorem box18909_15_gram81_checked : box18909_15_gram81.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram69_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram81_run box18909_15_gram81_left_eq box18909_15_gram81_right_eq box18909_15_gram82_checked box18909_15_gram87_checked

def box18909_15_gram69 : Tree 12 := .split 0 0x0 3 9 (-84258631829563) box18909_15_gram70 box18909_15_gram81
private theorem box18909_15_gram69_checked : box18909_15_gram69.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram68_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram69_run box18909_15_gram69_left_eq box18909_15_gram69_right_eq box18909_15_gram70_checked box18909_15_gram81_checked

private def box18909_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram68_right.bind (run row18909Orientation.signs 9 0x215360525031213032102153539143919351))).map Grid.toRows)
private def box18909_15_gram92_run0 : Option (Grid 12) := box18909_15_gram92_run0Rows.map Grid.ofRows
private theorem box18909_15_gram92_run0_eq : (box18909_15_gram68_right.bind (run row18909Orientation.signs 9 0x215360525031213032102153539143919351)) = box18909_15_gram92_run0 := by decide +kernel

private theorem box18909_15_gram92_run : box18909_15_gram68_right.bind (run row18909Orientation.signs 9 0x215360525031213032102153539143919351) = box18909_15_gram92_run0 :=
  box18909_15_gram92_run0_eq

private def box18909_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram92_run0 0 0 5 9 (23216709254293) false).map Grid.toRows)
private def box18909_15_gram92_left : Option (Grid 12) := box18909_15_gram92_leftRows.map Grid.ofRows
private theorem box18909_15_gram92_left_eq : splitChild? row18909Orientation.signs box18909_15_gram92_run0 0 0 5 9 (23216709254293) false = box18909_15_gram92_left := by decide +kernel

private def box18909_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram92_run0 0 0 5 9 (23216709254293) true).map Grid.toRows)
private def box18909_15_gram92_right : Option (Grid 12) := box18909_15_gram92_rightRows.map Grid.ofRows
private theorem box18909_15_gram92_right_eq : splitChild? row18909Orientation.signs box18909_15_gram92_run0 0 0 5 9 (23216709254293) true = box18909_15_gram92_right := by decide +kernel

private def box18909_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram92_left.bind (run row18909Orientation.signs 18 0x635265326391321065946194649321536392435154316390925354915391935190513210))).map Grid.toRows)
private def box18909_15_gram93_run0 : Option (Grid 12) := box18909_15_gram93_run0Rows.map Grid.ofRows
private theorem box18909_15_gram93_run0_eq : (box18909_15_gram92_left.bind (run row18909Orientation.signs 18 0x635265326391321065946194649321536392435154316390925354915391935190513210)) = box18909_15_gram93_run0 := by decide +kernel

private theorem box18909_15_gram93_run : box18909_15_gram92_left.bind (run row18909Orientation.signs 18 0x635265326391321065946194649321536392435154316390925354915391935190513210) = box18909_15_gram93_run0 :=
  box18909_15_gram93_run0_eq

def box18909_15_gram93 : Tree 12 := .close 18 0x635265326391321065946194649321536392435154316390925354915391935190513210
private theorem box18909_15_gram93_checked : box18909_15_gram93.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram92_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram93_run (by decide +kernel)

private def box18909_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram92_right.bind (run row18909Orientation.signs 22 0x3120219661956194645361526532639161946593649363926390925360924351321092535491905121303210))).map Grid.toRows)
private def box18909_15_gram94_run0 : Option (Grid 12) := box18909_15_gram94_run0Rows.map Grid.ofRows
private theorem box18909_15_gram94_run0_eq : (box18909_15_gram92_right.bind (run row18909Orientation.signs 22 0x3120219661956194645361526532639161946593649363926390925360924351321092535491905121303210)) = box18909_15_gram94_run0 := by decide +kernel

private theorem box18909_15_gram94_run : box18909_15_gram92_right.bind (run row18909Orientation.signs 22 0x3120219661956194645361526532639161946593649363926390925360924351321092535491905121303210) = box18909_15_gram94_run0 :=
  box18909_15_gram94_run0_eq

def box18909_15_gram94 : Tree 12 := .close 22 0x3120219661956194645361526532639161946593649363926390925360924351321092535491905121303210
private theorem box18909_15_gram94_checked : box18909_15_gram94.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram92_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram94_run (by decide +kernel)

def box18909_15_gram92 : Tree 12 := .split 9 0x215360525031213032102153539143919351 5 9 (23216709254293) box18909_15_gram93 box18909_15_gram94
private theorem box18909_15_gram92_checked : box18909_15_gram92.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram68_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram92_run box18909_15_gram92_left_eq box18909_15_gram92_right_eq box18909_15_gram93_checked box18909_15_gram94_checked

def box18909_15_gram68 : Tree 12 := .split 0 0x0 1 9 (58270804257926) box18909_15_gram69 box18909_15_gram92
theorem box18909_15_gram68_checked : box18909_15_gram68.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram67_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram68_run box18909_15_gram68_left_eq box18909_15_gram68_right_eq box18909_15_gram69_checked box18909_15_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
