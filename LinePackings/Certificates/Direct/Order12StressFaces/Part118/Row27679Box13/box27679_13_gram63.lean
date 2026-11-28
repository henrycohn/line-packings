module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.Bounds

/-! # Gram checks for row 27679 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_13_gram63_run : box27679_13_gram57_right.bind (run row27679Orientation.signs 0 0x0) = box27679_13_gram57_right :=
  run_from_zero row27679Orientation.signs 0 box27679_13_gram57_right

private def box27679_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram57_right 0 0 3 4 (136184560629395) false).map Grid.toRows)
private def box27679_13_gram63_left : Option (Grid 12) := box27679_13_gram63_leftRows.map Grid.ofRows
private theorem box27679_13_gram63_left_eq : splitChild? row27679Orientation.signs box27679_13_gram57_right 0 0 3 4 (136184560629395) false = box27679_13_gram63_left := by decide +kernel

private def box27679_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram57_right 0 0 3 4 (136184560629395) true).map Grid.toRows)
private def box27679_13_gram63_right : Option (Grid 12) := box27679_13_gram63_rightRows.map Grid.ofRows
private theorem box27679_13_gram63_right_eq : splitChild? row27679Orientation.signs box27679_13_gram57_right 0 0 3 4 (136184560629395) true = box27679_13_gram63_right := by decide +kernel

private def box27679_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram63_left.bind (run row27679Orientation.signs 17 0x3210a897547197419840213080737563914390438043327175417341704154314031))).map Grid.toRows)
private def box27679_13_gram64_run0 : Option (Grid 12) := box27679_13_gram64_run0Rows.map Grid.ofRows
private theorem box27679_13_gram64_run0_eq : (box27679_13_gram63_left.bind (run row27679Orientation.signs 17 0x3210a897547197419840213080737563914390438043327175417341704154314031)) = box27679_13_gram64_run0 := by decide +kernel

private theorem box27679_13_gram64_run : box27679_13_gram63_left.bind (run row27679Orientation.signs 17 0x3210a897547197419840213080737563914390438043327175417341704154314031) = box27679_13_gram64_run0 :=
  box27679_13_gram64_run0_eq

private def box27679_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram64_run0 0 0 1 7 (-105705241317114) false).map Grid.toRows)
private def box27679_13_gram64_left : Option (Grid 12) := box27679_13_gram64_leftRows.map Grid.ofRows
private theorem box27679_13_gram64_left_eq : splitChild? row27679Orientation.signs box27679_13_gram64_run0 0 0 1 7 (-105705241317114) false = box27679_13_gram64_left := by decide +kernel

private def box27679_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram64_run0 0 0 1 7 (-105705241317114) true).map Grid.toRows)
private def box27679_13_gram64_right : Option (Grid 12) := box27679_13_gram64_rightRows.map Grid.ofRows
private theorem box27679_13_gram64_right_eq : splitChild? row27679Orientation.signs box27679_13_gram64_run0 0 0 1 7 (-105705241317114) true = box27679_13_gram64_right := by decide +kernel

private def box27679_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram64_left.bind (run row27679Orientation.signs 32 0xa175a17475a3a453543153a7a387a37575a3a821a32121303210a387a17575a38273a1325341a82121303210a397a387a1758273217375635471827132719741754173415341))).map Grid.toRows)
private def box27679_13_gram65_run0 : Option (Grid 12) := box27679_13_gram65_run0Rows.map Grid.ofRows
private theorem box27679_13_gram65_run0_eq : (box27679_13_gram64_left.bind (run row27679Orientation.signs 32 0xa175a17475a3a453543153a7a387a37575a3a821a32121303210a387a17575a38273a1325341a82121303210a397a387a1758273217375635471827132719741754173415341)) = box27679_13_gram65_run0 := by decide +kernel

private def box27679_13_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram65_run0.bind (run row27679Orientation.signs 3 0xa175a17475a3))).map Grid.toRows)
private def box27679_13_gram65_run32 : Option (Grid 12) := box27679_13_gram65_run32Rows.map Grid.ofRows
private theorem box27679_13_gram65_run32_eq : (box27679_13_gram65_run0.bind (run row27679Orientation.signs 3 0xa175a17475a3)) = box27679_13_gram65_run32 := by decide +kernel

private theorem box27679_13_gram65_run : box27679_13_gram64_left.bind (run row27679Orientation.signs 35 0xa175a17475a3a453543153a7a387a37575a3a821a32121303210a387a17575a38273a1325341a82121303210a397a387a1758273217375635471827132719741754173415341) = box27679_13_gram65_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0xa175a17475a3a453543153a7a387a37575a3a821a32121303210a387a17575a38273a1325341a82121303210a397a387a1758273217375635471827132719741754173415341 box27679_13_gram65_run0_eq (box27679_13_gram65_run32_eq)

def box27679_13_gram65 : Tree 12 := .close 35 0xa175a17475a3a453543153a7a387a37575a3a821a32121303210a387a17575a38273a1325341a82121303210a397a387a1758273217375635471827132719741754173415341
private theorem box27679_13_gram65_checked : box27679_13_gram65.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram64_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram65_run (by decide +kernel)

private def box27679_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram64_right.bind (run row27679Orientation.signs 32 0x73a573547583547185a753a7a38773a5a375a85475a3547153a7a387a375a854a35475a3a453a47154715341854085a7a387a175a174a854a35475a3a453a471547153415031854085a7a387a175a8b4a17475a3a453547153415041a387a8b475a3a45354715341a38775a35471a897a397a3878073756398719741734153417041))).map Grid.toRows)
private def box27679_13_gram66_run0 : Option (Grid 12) := box27679_13_gram66_run0Rows.map Grid.ofRows
private theorem box27679_13_gram66_run0_eq : (box27679_13_gram64_right.bind (run row27679Orientation.signs 32 0x73a573547583547185a753a7a38773a5a375a85475a3547153a7a387a375a854a35475a3a453a47154715341854085a7a387a175a174a854a35475a3a453a471547153415031854085a7a387a175a8b4a17475a3a453547153415041a387a8b475a3a45354715341a38775a35471a897a397a3878073756398719741734153417041)) = box27679_13_gram66_run0 := by decide +kernel

private def box27679_13_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram66_run0.bind (run row27679Orientation.signs 32 0x73a573547583547185a753a7a38773a5a375a85475a3547153a7a387a375a854a35475a3a453a47154715341854085a7a387a175a174a854a35475a3a453a4715471))).map Grid.toRows)
private def box27679_13_gram66_run32 : Option (Grid 12) := box27679_13_gram66_run32Rows.map Grid.ofRows
private theorem box27679_13_gram66_run32_eq : (box27679_13_gram66_run0.bind (run row27679Orientation.signs 32 0x73a573547583547185a753a7a38773a5a375a85475a3547153a7a387a375a854a35475a3a453a47154715341854085a7a387a175a174a854a35475a3a453a4715471)) = box27679_13_gram66_run32 := by decide +kernel

private def box27679_13_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram66_run32.bind (run row27679Orientation.signs 1 0x73a5))).map Grid.toRows)
private def box27679_13_gram66_run64 : Option (Grid 12) := box27679_13_gram66_run64Rows.map Grid.ofRows
private theorem box27679_13_gram66_run64_eq : (box27679_13_gram66_run32.bind (run row27679Orientation.signs 1 0x73a5)) = box27679_13_gram66_run64 := by decide +kernel

private theorem box27679_13_gram66_run : box27679_13_gram64_right.bind (run row27679Orientation.signs 65 0x73a573547583547185a753a7a38773a5a375a85475a3547153a7a387a375a854a35475a3a453a47154715341854085a7a387a175a174a854a35475a3a453a471547153415031854085a7a387a175a8b4a17475a3a453547153415041a387a8b475a3a45354715341a38775a35471a897a397a3878073756398719741734153417041) = box27679_13_gram66_run64 :=
  run_from_eq row27679Orientation.signs 32 33 0x73a573547583547185a753a7a38773a5a375a85475a3547153a7a387a375a854a35475a3a453a47154715341854085a7a387a175a174a854a35475a3a453a471547153415031854085a7a387a175a8b4a17475a3a453547153415041a387a8b475a3a45354715341a38775a35471a897a397a3878073756398719741734153417041 box27679_13_gram66_run0_eq (run_from_eq row27679Orientation.signs 32 1 0x73a573547583547185a753a7a38773a5a375a85475a3547153a7a387a375a854a35475a3a453a47154715341854085a7a387a175a174a854a35475a3a453a4715471 box27679_13_gram66_run32_eq (box27679_13_gram66_run64_eq))

def box27679_13_gram66 : Tree 12 := .close 65 0x73a573547583547185a753a7a38773a5a375a85475a3547153a7a387a375a854a35475a3a453a47154715341854085a7a387a175a174a854a35475a3a453a471547153415031854085a7a387a175a8b4a17475a3a453547153415041a387a8b475a3a45354715341a38775a35471a897a397a3878073756398719741734153417041
private theorem box27679_13_gram66_checked : box27679_13_gram66.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram64_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram66_run (by decide +kernel)

def box27679_13_gram64 : Tree 12 := .split 17 0x3210a897547197419840213080737563914390438043327175417341704154314031 1 7 (-105705241317114) box27679_13_gram65 box27679_13_gram66
private theorem box27679_13_gram64_checked : box27679_13_gram64.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram63_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram64_run box27679_13_gram64_left_eq box27679_13_gram64_right_eq box27679_13_gram65_checked box27679_13_gram66_checked

private def box27679_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram63_right.bind (run row27679Orientation.signs 5 0x91439043804373414031))).map Grid.toRows)
private def box27679_13_gram67_run0 : Option (Grid 12) := box27679_13_gram67_run0Rows.map Grid.ofRows
private theorem box27679_13_gram67_run0_eq : (box27679_13_gram63_right.bind (run row27679Orientation.signs 5 0x91439043804373414031)) = box27679_13_gram67_run0 := by decide +kernel

private theorem box27679_13_gram67_run : box27679_13_gram63_right.bind (run row27679Orientation.signs 5 0x91439043804373414031) = box27679_13_gram67_run0 :=
  box27679_13_gram67_run0_eq

private def box27679_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram67_run0 0 0 1 7 (-105705241317114) false).map Grid.toRows)
private def box27679_13_gram67_left : Option (Grid 12) := box27679_13_gram67_leftRows.map Grid.ofRows
private theorem box27679_13_gram67_left_eq : splitChild? row27679Orientation.signs box27679_13_gram67_run0 0 0 1 7 (-105705241317114) false = box27679_13_gram67_left := by decide +kernel

private def box27679_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram67_run0 0 0 1 7 (-105705241317114) true).map Grid.toRows)
private def box27679_13_gram67_right : Option (Grid 12) := box27679_13_gram67_rightRows.map Grid.ofRows
private theorem box27679_13_gram67_right_eq : splitChild? row27679Orientation.signs box27679_13_gram67_run0 0 0 1 7 (-105705241317114) true = box27679_13_gram67_right := by decide +kernel

private def box27679_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram67_left.bind (run row27679Orientation.signs 9 0xa387a8b4a4737563a397a387974175417341))).map Grid.toRows)
private def box27679_13_gram68_run0 : Option (Grid 12) := box27679_13_gram68_run0Rows.map Grid.ofRows
private theorem box27679_13_gram68_run0_eq : (box27679_13_gram67_left.bind (run row27679Orientation.signs 9 0xa387a8b4a4737563a397a387974175417341)) = box27679_13_gram68_run0 := by decide +kernel

private theorem box27679_13_gram68_run : box27679_13_gram67_left.bind (run row27679Orientation.signs 9 0xa387a8b4a4737563a397a387974175417341) = box27679_13_gram68_run0 :=
  box27679_13_gram68_run0_eq

private def box27679_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram68_run0 0 0 3 4 (140938383099607) false).map Grid.toRows)
private def box27679_13_gram68_left : Option (Grid 12) := box27679_13_gram68_leftRows.map Grid.ofRows
private theorem box27679_13_gram68_left_eq : splitChild? row27679Orientation.signs box27679_13_gram68_run0 0 0 3 4 (140938383099607) false = box27679_13_gram68_left := by decide +kernel

private def box27679_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram68_run0 0 0 3 4 (140938383099607) true).map Grid.toRows)
private def box27679_13_gram68_right : Option (Grid 12) := box27679_13_gram68_rightRows.map Grid.ofRows
private theorem box27679_13_gram68_right_eq : splitChild? row27679Orientation.signs box27679_13_gram68_run0 0 0 3 4 (140938383099607) true = box27679_13_gram68_right := by decide +kernel

private def box27679_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram68_left.bind (run row27679Orientation.signs 32 0x53a7a38773a5a37575a353a7a387a375a854a354a47154715341854085a7a175a17475a3a45354718430a397a387a8b475a3a473807375417341704154314031))).map Grid.toRows)
private def box27679_13_gram69_run0 : Option (Grid 12) := box27679_13_gram69_run0Rows.map Grid.ofRows
private theorem box27679_13_gram69_run0_eq : (box27679_13_gram68_left.bind (run row27679Orientation.signs 32 0x53a7a38773a5a37575a353a7a387a375a854a354a47154715341854085a7a175a17475a3a45354718430a397a387a8b475a3a473807375417341704154314031)) = box27679_13_gram69_run0 := by decide +kernel

private theorem box27679_13_gram69_run : box27679_13_gram68_left.bind (run row27679Orientation.signs 32 0x53a7a38773a5a37575a353a7a387a375a854a354a47154715341854085a7a175a17475a3a45354718430a397a387a8b475a3a473807375417341704154314031) = box27679_13_gram69_run0 :=
  box27679_13_gram69_run0_eq

def box27679_13_gram69 : Tree 12 := .close 32 0x53a7a38773a5a37575a353a7a387a375a854a354a47154715341854085a7a175a17475a3a45354718430a397a387a8b475a3a473807375417341704154314031
private theorem box27679_13_gram69_checked : box27679_13_gram69.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram68_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram69_run (by decide +kernel)

private def box27679_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram68_right.bind (run row27679Orientation.signs 32 0x90baa0b9b054a054a073a971a4715471b5a9a375a17575a3a193a97195715341a9b0a197a387a895a095a375a175b084a35475a3a073a453a9719571a47154715341a9b0b4908540a197a387a087a895a095a175b084a35475a3a4539571a47154715341a9b0b490854085a7a387a895a095a175b084a17475a3a973a473a0735043957154715341b490854085a7a897a397a097a387a8b4b08475a3b083a4735471974198308430a397a387a087a8b4b38475a3a47380739843914390438043734170414031))).map Grid.toRows)
private def box27679_13_gram70_run0 : Option (Grid 12) := box27679_13_gram70_run0Rows.map Grid.ofRows
private theorem box27679_13_gram70_run0_eq : (box27679_13_gram68_right.bind (run row27679Orientation.signs 32 0x90baa0b9b054a054a073a971a4715471b5a9a375a17575a3a193a97195715341a9b0a197a387a895a095a375a175b084a35475a3a073a453a9719571a47154715341a9b0b4908540a197a387a087a895a095a175b084a35475a3a4539571a47154715341a9b0b490854085a7a387a895a095a175b084a17475a3a973a473a0735043957154715341b490854085a7a897a397a097a387a8b4b08475a3b083a4735471974198308430a397a387a087a8b4b38475a3a47380739843914390438043734170414031)) = box27679_13_gram70_run0 := by decide +kernel

private def box27679_13_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram70_run0.bind (run row27679Orientation.signs 32 0x90baa0b9b054a054a073a971a4715471b5a9a375a17575a3a193a97195715341a9b0a197a387a895a095a375a175b084a35475a3a073a453a9719571a47154715341a9b0b4908540a197a387a087a895a095a175b084a35475a3a4539571a47154715341a9b0b490854085a7a387a895a095a175b084a17475a3a973a473a073504395715471))).map Grid.toRows)
private def box27679_13_gram70_run32 : Option (Grid 12) := box27679_13_gram70_run32Rows.map Grid.ofRows
private theorem box27679_13_gram70_run32_eq : (box27679_13_gram70_run0.bind (run row27679Orientation.signs 32 0x90baa0b9b054a054a073a971a4715471b5a9a375a17575a3a193a97195715341a9b0a197a387a895a095a375a175b084a35475a3a073a453a9719571a47154715341a9b0b4908540a197a387a087a895a095a175b084a35475a3a4539571a47154715341a9b0b490854085a7a387a895a095a175b084a17475a3a973a473a073504395715471)) = box27679_13_gram70_run32 := by decide +kernel

private def box27679_13_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram70_run32.bind (run row27679Orientation.signs 32 0x90baa0b9b054a054a073a971a4715471b5a9a375a17575a3a193a97195715341a9b0a197a387a895a095a375a175b084a35475a3a073a453a9719571a47154715341a9b0b490))).map Grid.toRows)
private def box27679_13_gram70_run64 : Option (Grid 12) := box27679_13_gram70_run64Rows.map Grid.ofRows
private theorem box27679_13_gram70_run64_eq : (box27679_13_gram70_run32.bind (run row27679Orientation.signs 32 0x90baa0b9b054a054a073a971a4715471b5a9a375a17575a3a193a97195715341a9b0a197a387a895a095a375a175b084a35475a3a073a453a9719571a47154715341a9b0b490)) = box27679_13_gram70_run64 := by decide +kernel

private def box27679_13_gram70_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram70_run64.bind (run row27679Orientation.signs 3 0x90baa0b9b054))).map Grid.toRows)
private def box27679_13_gram70_run96 : Option (Grid 12) := box27679_13_gram70_run96Rows.map Grid.ofRows
private theorem box27679_13_gram70_run96_eq : (box27679_13_gram70_run64.bind (run row27679Orientation.signs 3 0x90baa0b9b054)) = box27679_13_gram70_run96 := by decide +kernel

private theorem box27679_13_gram70_run : box27679_13_gram68_right.bind (run row27679Orientation.signs 99 0x90baa0b9b054a054a073a971a4715471b5a9a375a17575a3a193a97195715341a9b0a197a387a895a095a375a175b084a35475a3a073a453a9719571a47154715341a9b0b4908540a197a387a087a895a095a175b084a35475a3a4539571a47154715341a9b0b490854085a7a387a895a095a175b084a17475a3a973a473a0735043957154715341b490854085a7a897a397a097a387a8b4b08475a3b083a4735471974198308430a397a387a087a8b4b38475a3a47380739843914390438043734170414031) = box27679_13_gram70_run96 :=
  run_from_eq row27679Orientation.signs 32 67 0x90baa0b9b054a054a073a971a4715471b5a9a375a17575a3a193a97195715341a9b0a197a387a895a095a375a175b084a35475a3a073a453a9719571a47154715341a9b0b4908540a197a387a087a895a095a175b084a35475a3a4539571a47154715341a9b0b490854085a7a387a895a095a175b084a17475a3a973a473a0735043957154715341b490854085a7a897a397a097a387a8b4b08475a3b083a4735471974198308430a397a387a087a8b4b38475a3a47380739843914390438043734170414031 box27679_13_gram70_run0_eq (run_from_eq row27679Orientation.signs 32 35 0x90baa0b9b054a054a073a971a4715471b5a9a375a17575a3a193a97195715341a9b0a197a387a895a095a375a175b084a35475a3a073a453a9719571a47154715341a9b0b4908540a197a387a087a895a095a175b084a35475a3a4539571a47154715341a9b0b490854085a7a387a895a095a175b084a17475a3a973a473a073504395715471 box27679_13_gram70_run32_eq (run_from_eq row27679Orientation.signs 32 3 0x90baa0b9b054a054a073a971a4715471b5a9a375a17575a3a193a97195715341a9b0a197a387a895a095a375a175b084a35475a3a073a453a9719571a47154715341a9b0b490 box27679_13_gram70_run64_eq (box27679_13_gram70_run96_eq)))

def box27679_13_gram70 : Tree 12 := .close 99 0x90baa0b9b054a054a073a971a4715471b5a9a375a17575a3a193a97195715341a9b0a197a387a895a095a375a175b084a35475a3a073a453a9719571a47154715341a9b0b4908540a197a387a087a895a095a175b084a35475a3a4539571a47154715341a9b0b490854085a7a387a895a095a175b084a17475a3a973a473a0735043957154715341b490854085a7a897a397a097a387a8b4b08475a3b083a4735471974198308430a397a387a087a8b4b38475a3a47380739843914390438043734170414031
private theorem box27679_13_gram70_checked : box27679_13_gram70.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram68_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram70_run (by decide +kernel)

def box27679_13_gram68 : Tree 12 := .split 9 0xa387a8b4a4737563a397a387974175417341 3 4 (140938383099607) box27679_13_gram69 box27679_13_gram70
private theorem box27679_13_gram68_checked : box27679_13_gram68.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram67_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram68_run box27679_13_gram68_left_eq box27679_13_gram68_right_eq box27679_13_gram69_checked box27679_13_gram70_checked

private def box27679_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram67_right.bind (run row27679Orientation.signs 18 0x5471a38775a3a897a387a8b4a473756353419840a397a387807354719741734170417031))).map Grid.toRows)
private def box27679_13_gram71_run0 : Option (Grid 12) := box27679_13_gram71_run0Rows.map Grid.ofRows
private theorem box27679_13_gram71_run0_eq : (box27679_13_gram67_right.bind (run row27679Orientation.signs 18 0x5471a38775a3a897a387a8b4a473756353419840a397a387807354719741734170417031)) = box27679_13_gram71_run0 := by decide +kernel

private theorem box27679_13_gram71_run : box27679_13_gram67_right.bind (run row27679Orientation.signs 18 0x5471a38775a3a897a387a8b4a473756353419840a397a387807354719741734170417031) = box27679_13_gram71_run0 :=
  box27679_13_gram71_run0_eq

private def box27679_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram71_run0 0 0 3 4 (140938383099607) false).map Grid.toRows)
private def box27679_13_gram71_left : Option (Grid 12) := box27679_13_gram71_leftRows.map Grid.ofRows
private theorem box27679_13_gram71_left_eq : splitChild? row27679Orientation.signs box27679_13_gram71_run0 0 0 3 4 (140938383099607) false = box27679_13_gram71_left := by decide +kernel

private def box27679_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram71_run0 0 0 3 4 (140938383099607) true).map Grid.toRows)
private def box27679_13_gram71_right : Option (Grid 12) := box27679_13_gram71_rightRows.map Grid.ofRows
private theorem box27679_13_gram71_right_eq : splitChild? row27679Orientation.signs box27679_13_gram71_run0 0 0 3 4 (140938383099607) true = box27679_13_gram71_right := by decide +kernel

private def box27679_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram71_left.bind (run row27679Orientation.signs 32 0x87a5a87585a475a38573a453a47154715371a8b984a7a375a17575a3a453a971a871a47154715371a9b0a095a375a175b08475a3a07395718471a3715341a9b0b490a387a187a087a895a095a175b08475a381939873987195718571847154715341a9b0b49085a7a397a387a895a095a8b4b08475a3a9738173a073a453957154719741984085408430813085a7a397a097a387a087a8b475a3a473807398439143904380437541734153417041504154314031))).map Grid.toRows)
private def box27679_13_gram72_run0 : Option (Grid 12) := box27679_13_gram72_run0Rows.map Grid.ofRows
private theorem box27679_13_gram72_run0_eq : (box27679_13_gram71_left.bind (run row27679Orientation.signs 32 0x87a5a87585a475a38573a453a47154715371a8b984a7a375a17575a3a453a971a871a47154715371a9b0a095a375a175b08475a3a07395718471a3715341a9b0b490a387a187a087a895a095a175b08475a381939873987195718571847154715341a9b0b49085a7a397a387a895a095a8b4b08475a3a9738173a073a453957154719741984085408430813085a7a397a097a387a087a8b475a3a473807398439143904380437541734153417041504154314031)) = box27679_13_gram72_run0 := by decide +kernel

private def box27679_13_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram72_run0.bind (run row27679Orientation.signs 32 0x87a5a87585a475a38573a453a47154715371a8b984a7a375a17575a3a453a971a871a47154715371a9b0a095a375a175b08475a3a07395718471a3715341a9b0b490a387a187a087a895a095a175b08475a381939873987195718571847154715341a9b0b49085a7a397a387a895a095a8b4b084))).map Grid.toRows)
private def box27679_13_gram72_run32 : Option (Grid 12) := box27679_13_gram72_run32Rows.map Grid.ofRows
private theorem box27679_13_gram72_run32_eq : (box27679_13_gram72_run0.bind (run row27679Orientation.signs 32 0x87a5a87585a475a38573a453a47154715371a8b984a7a375a17575a3a453a971a871a47154715371a9b0a095a375a175b08475a3a07395718471a3715341a9b0b490a387a187a087a895a095a175b08475a381939873987195718571847154715341a9b0b49085a7a397a387a895a095a8b4b084)) = box27679_13_gram72_run32 := by decide +kernel

private def box27679_13_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram72_run32.bind (run row27679Orientation.signs 26 0x87a5a87585a475a38573a453a47154715371a8b984a7a375a17575a3a453a971a871a47154715371a9b0a095a375a175b08475a3))).map Grid.toRows)
private def box27679_13_gram72_run64 : Option (Grid 12) := box27679_13_gram72_run64Rows.map Grid.ofRows
private theorem box27679_13_gram72_run64_eq : (box27679_13_gram72_run32.bind (run row27679Orientation.signs 26 0x87a5a87585a475a38573a453a47154715371a8b984a7a375a17575a3a453a971a871a47154715371a9b0a095a375a175b08475a3)) = box27679_13_gram72_run64 := by decide +kernel

private theorem box27679_13_gram72_run : box27679_13_gram71_left.bind (run row27679Orientation.signs 90 0x87a5a87585a475a38573a453a47154715371a8b984a7a375a17575a3a453a971a871a47154715371a9b0a095a375a175b08475a3a07395718471a3715341a9b0b490a387a187a087a895a095a175b08475a381939873987195718571847154715341a9b0b49085a7a397a387a895a095a8b4b08475a3a9738173a073a453957154719741984085408430813085a7a397a097a387a087a8b475a3a473807398439143904380437541734153417041504154314031) = box27679_13_gram72_run64 :=
  run_from_eq row27679Orientation.signs 32 58 0x87a5a87585a475a38573a453a47154715371a8b984a7a375a17575a3a453a971a871a47154715371a9b0a095a375a175b08475a3a07395718471a3715341a9b0b490a387a187a087a895a095a175b08475a381939873987195718571847154715341a9b0b49085a7a397a387a895a095a8b4b08475a3a9738173a073a453957154719741984085408430813085a7a397a097a387a087a8b475a3a473807398439143904380437541734153417041504154314031 box27679_13_gram72_run0_eq (run_from_eq row27679Orientation.signs 32 26 0x87a5a87585a475a38573a453a47154715371a8b984a7a375a17575a3a453a971a871a47154715371a9b0a095a375a175b08475a3a07395718471a3715341a9b0b490a387a187a087a895a095a175b08475a381939873987195718571847154715341a9b0b49085a7a397a387a895a095a8b4b084 box27679_13_gram72_run32_eq (box27679_13_gram72_run64_eq))

def box27679_13_gram72 : Tree 12 := .close 90 0x87a5a87585a475a38573a453a47154715371a8b984a7a375a17575a3a453a971a871a47154715371a9b0a095a375a175b08475a3a07395718471a3715341a9b0b490a387a187a087a895a095a175b08475a381939873987195718571847154715341a9b0b49085a7a397a387a895a095a8b4b08475a3a9738173a073a453957154719741984085408430813085a7a397a097a387a087a8b475a3a473807398439143904380437541734153417041504154314031
private theorem box27679_13_gram72_checked : box27679_13_gram72.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram71_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram72_run (by decide +kernel)

private def box27679_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram71_right.bind (run row27679Orientation.signs 32 0xa17575a354715341a39575a3957154715341a9b0a395a09575a3a073957154715341a9b0a095b08475a3a387a087a895a395957154715341a9b0b49085a7a087a895a095b08475a39571857154715341a9b0b49085a7a387a087a895a095b08475a350439871957185718471547185a7a397a387a8b475a3a973a473817397415341b4908130a097a387a8b4b0848193b083a47380739843914390438043734170414031))).map Grid.toRows)
private def box27679_13_gram73_run0 : Option (Grid 12) := box27679_13_gram73_run0Rows.map Grid.ofRows
private theorem box27679_13_gram73_run0_eq : (box27679_13_gram71_right.bind (run row27679Orientation.signs 32 0xa17575a354715341a39575a3957154715341a9b0a395a09575a3a073957154715341a9b0a095b08475a3a387a087a895a395957154715341a9b0b49085a7a087a895a095b08475a39571857154715341a9b0b49085a7a387a087a895a095b08475a350439871957185718471547185a7a397a387a8b475a3a973a473817397415341b4908130a097a387a8b4b0848193b083a47380739843914390438043734170414031)) = box27679_13_gram73_run0 := by decide +kernel

private def box27679_13_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram73_run0.bind (run row27679Orientation.signs 32 0xa17575a354715341a39575a3957154715341a9b0a395a09575a3a073957154715341a9b0a095b08475a3a387a087a895a395957154715341a9b0b49085a7a087a895a095b08475a39571857154715341a9b0b49085a7a387a087a895a095b08475a35043))).map Grid.toRows)
private def box27679_13_gram73_run32 : Option (Grid 12) := box27679_13_gram73_run32Rows.map Grid.ofRows
private theorem box27679_13_gram73_run32_eq : (box27679_13_gram73_run0.bind (run row27679Orientation.signs 32 0xa17575a354715341a39575a3957154715341a9b0a395a09575a3a073957154715341a9b0a095b08475a3a387a087a895a395957154715341a9b0b49085a7a087a895a095b08475a39571857154715341a9b0b49085a7a387a087a895a095b08475a35043)) = box27679_13_gram73_run32 := by decide +kernel

private def box27679_13_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram73_run32.bind (run row27679Orientation.signs 18 0xa17575a354715341a39575a3957154715341a9b0a395a09575a3a073957154715341a9b0))).map Grid.toRows)
private def box27679_13_gram73_run64 : Option (Grid 12) := box27679_13_gram73_run64Rows.map Grid.ofRows
private theorem box27679_13_gram73_run64_eq : (box27679_13_gram73_run32.bind (run row27679Orientation.signs 18 0xa17575a354715341a39575a3957154715341a9b0a395a09575a3a073957154715341a9b0)) = box27679_13_gram73_run64 := by decide +kernel

private theorem box27679_13_gram73_run : box27679_13_gram71_right.bind (run row27679Orientation.signs 82 0xa17575a354715341a39575a3957154715341a9b0a395a09575a3a073957154715341a9b0a095b08475a3a387a087a895a395957154715341a9b0b49085a7a087a895a095b08475a39571857154715341a9b0b49085a7a387a087a895a095b08475a350439871957185718471547185a7a397a387a8b475a3a973a473817397415341b4908130a097a387a8b4b0848193b083a47380739843914390438043734170414031) = box27679_13_gram73_run64 :=
  run_from_eq row27679Orientation.signs 32 50 0xa17575a354715341a39575a3957154715341a9b0a395a09575a3a073957154715341a9b0a095b08475a3a387a087a895a395957154715341a9b0b49085a7a087a895a095b08475a39571857154715341a9b0b49085a7a387a087a895a095b08475a350439871957185718471547185a7a397a387a8b475a3a973a473817397415341b4908130a097a387a8b4b0848193b083a47380739843914390438043734170414031 box27679_13_gram73_run0_eq (run_from_eq row27679Orientation.signs 32 18 0xa17575a354715341a39575a3957154715341a9b0a395a09575a3a073957154715341a9b0a095b08475a3a387a087a895a395957154715341a9b0b49085a7a087a895a095b08475a39571857154715341a9b0b49085a7a387a087a895a095b08475a35043 box27679_13_gram73_run32_eq (box27679_13_gram73_run64_eq))

private def box27679_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram73_run64 0 0 1 7 (-101370633027404) false).map Grid.toRows)
private def box27679_13_gram73_left : Option (Grid 12) := box27679_13_gram73_leftRows.map Grid.ofRows
private theorem box27679_13_gram73_left_eq : splitChild? row27679Orientation.signs box27679_13_gram73_run64 0 0 1 7 (-101370633027404) false = box27679_13_gram73_left := by decide +kernel

private def box27679_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram73_run64 0 0 1 7 (-101370633027404) true).map Grid.toRows)
private def box27679_13_gram73_right : Option (Grid 12) := box27679_13_gram73_rightRows.map Grid.ofRows
private theorem box27679_13_gram73_right_eq : splitChild? row27679Orientation.signs box27679_13_gram73_run64 0 0 1 7 (-101370633027404) true = box27679_13_gram73_right := by decide +kernel

private def box27679_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram73_left.bind (run row27679Orientation.signs 9 0xa8b9a971a871a17581939873974175417341))).map Grid.toRows)
private def box27679_13_gram74_run0 : Option (Grid 12) := box27679_13_gram74_run0Rows.map Grid.ofRows
private theorem box27679_13_gram74_run0_eq : (box27679_13_gram73_left.bind (run row27679Orientation.signs 9 0xa8b9a971a871a17581939873974175417341)) = box27679_13_gram74_run0 := by decide +kernel

private theorem box27679_13_gram74_run : box27679_13_gram73_left.bind (run row27679Orientation.signs 9 0xa8b9a971a871a17581939873974175417341) = box27679_13_gram74_run0 :=
  box27679_13_gram74_run0_eq

def box27679_13_gram74 : Tree 12 := .close 9 0xa8b9a971a871a17581939873974175417341
private theorem box27679_13_gram74_checked : box27679_13_gram74.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram73_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram74_run (by decide +kernel)

private def box27679_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram73_right.bind (run row27679Orientation.signs 28 0x53a7a387a37575a3a8b9a971a871a9b0a375a175b08475a3a0738471b490a387a187a375b08475a38193987380738471a371974173415341))).map Grid.toRows)
private def box27679_13_gram75_run0 : Option (Grid 12) := box27679_13_gram75_run0Rows.map Grid.ofRows
private theorem box27679_13_gram75_run0_eq : (box27679_13_gram73_right.bind (run row27679Orientation.signs 28 0x53a7a387a37575a3a8b9a971a871a9b0a375a175b08475a3a0738471b490a387a187a375b08475a38193987380738471a371974173415341)) = box27679_13_gram75_run0 := by decide +kernel

private theorem box27679_13_gram75_run : box27679_13_gram73_right.bind (run row27679Orientation.signs 28 0x53a7a387a37575a3a8b9a971a871a9b0a375a175b08475a3a0738471b490a387a187a375b08475a38193987380738471a371974173415341) = box27679_13_gram75_run0 :=
  box27679_13_gram75_run0_eq

def box27679_13_gram75 : Tree 12 := .close 28 0x53a7a387a37575a3a8b9a971a871a9b0a375a175b08475a3a0738471b490a387a187a375b08475a38193987380738471a371974173415341
private theorem box27679_13_gram75_checked : box27679_13_gram75.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram73_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram75_run (by decide +kernel)

def box27679_13_gram73 : Tree 12 := .split 82 0xa17575a354715341a39575a3957154715341a9b0a395a09575a3a073957154715341a9b0a095b08475a3a387a087a895a395957154715341a9b0b49085a7a087a895a095b08475a39571857154715341a9b0b49085a7a387a087a895a095b08475a350439871957185718471547185a7a397a387a8b475a3a973a473817397415341b4908130a097a387a8b4b0848193b083a47380739843914390438043734170414031 1 7 (-101370633027404) box27679_13_gram74 box27679_13_gram75
private theorem box27679_13_gram73_checked : box27679_13_gram73.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram71_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram73_run box27679_13_gram73_left_eq box27679_13_gram73_right_eq box27679_13_gram74_checked box27679_13_gram75_checked

def box27679_13_gram71 : Tree 12 := .split 18 0x5471a38775a3a897a387a8b4a473756353419840a397a387807354719741734170417031 3 4 (140938383099607) box27679_13_gram72 box27679_13_gram73
private theorem box27679_13_gram71_checked : box27679_13_gram71.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram67_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram71_run box27679_13_gram71_left_eq box27679_13_gram71_right_eq box27679_13_gram72_checked box27679_13_gram73_checked

def box27679_13_gram67 : Tree 12 := .split 5 0x91439043804373414031 1 7 (-105705241317114) box27679_13_gram68 box27679_13_gram71
private theorem box27679_13_gram67_checked : box27679_13_gram67.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram63_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram67_run box27679_13_gram67_left_eq box27679_13_gram67_right_eq box27679_13_gram68_checked box27679_13_gram71_checked

def box27679_13_gram63 : Tree 12 := .split 0 0x0 3 4 (136184560629395) box27679_13_gram64 box27679_13_gram67
theorem box27679_13_gram63_checked : box27679_13_gram63.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram63_run box27679_13_gram63_left_eq box27679_13_gram63_right_eq box27679_13_gram64_checked box27679_13_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
