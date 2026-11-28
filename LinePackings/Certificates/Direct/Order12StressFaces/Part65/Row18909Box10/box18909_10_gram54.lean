module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.Bounds

/-! # Gram checks for row 18909 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_10_gram54_run : box18909_10_gram53_left.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram53_left :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram53_left

private def box18909_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram53_left 0 0 1 9 (54195819370557) false).map Grid.toRows)
private def box18909_10_gram54_left : Option (Grid 12) := box18909_10_gram54_leftRows.map Grid.ofRows
private theorem box18909_10_gram54_left_eq : splitChild? row18909Orientation.signs box18909_10_gram53_left 0 0 1 9 (54195819370557) false = box18909_10_gram54_left := by decide +kernel

private def box18909_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram53_left 0 0 1 9 (54195819370557) true).map Grid.toRows)
private def box18909_10_gram54_right : Option (Grid 12) := box18909_10_gram54_rightRows.map Grid.ofRows
private theorem box18909_10_gram54_right_eq : splitChild? row18909Orientation.signs box18909_10_gram53_left 0 0 1 9 (54195819370557) true = box18909_10_gram54_right := by decide +kernel

private def box18909_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram54_left.bind (run row18909Orientation.signs 2 0x61945491))).map Grid.toRows)
private def box18909_10_gram55_run0 : Option (Grid 12) := box18909_10_gram55_run0Rows.map Grid.ofRows
private theorem box18909_10_gram55_run0_eq : (box18909_10_gram54_left.bind (run row18909Orientation.signs 2 0x61945491)) = box18909_10_gram55_run0 := by decide +kernel

private theorem box18909_10_gram55_run : box18909_10_gram54_left.bind (run row18909Orientation.signs 2 0x61945491) = box18909_10_gram55_run0 :=
  box18909_10_gram55_run0_eq

private def box18909_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram55_run0 0 0 3 9 (-81581350341830) false).map Grid.toRows)
private def box18909_10_gram55_left : Option (Grid 12) := box18909_10_gram55_leftRows.map Grid.ofRows
private theorem box18909_10_gram55_left_eq : splitChild? row18909Orientation.signs box18909_10_gram55_run0 0 0 3 9 (-81581350341830) false = box18909_10_gram55_left := by decide +kernel

private def box18909_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram55_run0 0 0 3 9 (-81581350341830) true).map Grid.toRows)
private def box18909_10_gram55_right : Option (Grid 12) := box18909_10_gram55_rightRows.map Grid.ofRows
private theorem box18909_10_gram55_right_eq : splitChild? row18909Orientation.signs box18909_10_gram55_run0 0 0 3 9 (-81581350341830) true = box18909_10_gram55_right := by decide +kernel

private def box18909_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram55_left.bind (run row18909Orientation.signs 9 0x215375918541503163977193539143919031))).map Grid.toRows)
private def box18909_10_gram56_run0 : Option (Grid 12) := box18909_10_gram56_run0Rows.map Grid.ofRows
private theorem box18909_10_gram56_run0_eq : (box18909_10_gram55_left.bind (run row18909Orientation.signs 9 0x215375918541503163977193539143919031)) = box18909_10_gram56_run0 := by decide +kernel

private theorem box18909_10_gram56_run : box18909_10_gram55_left.bind (run row18909Orientation.signs 9 0x215375918541503163977193539143919031) = box18909_10_gram56_run0 :=
  box18909_10_gram56_run0_eq

private def box18909_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram56_run0 0 0 5 9 (13276215613997) false).map Grid.toRows)
private def box18909_10_gram56_left : Option (Grid 12) := box18909_10_gram56_leftRows.map Grid.ofRows
private theorem box18909_10_gram56_left_eq : splitChild? row18909Orientation.signs box18909_10_gram56_run0 0 0 5 9 (13276215613997) false = box18909_10_gram56_left := by decide +kernel

private def box18909_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram56_run0 0 0 5 9 (13276215613997) true).map Grid.toRows)
private def box18909_10_gram56_right : Option (Grid 12) := box18909_10_gram56_rightRows.map Grid.ofRows
private theorem box18909_10_gram56_right_eq : splitChild? row18909Orientation.signs box18909_10_gram56_run0 0 0 5 9 (13276215613997) true = box18909_10_gram56_right := by decide +kernel

private def box18909_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram56_left.bind (run row18909Orientation.signs 32 0x9385986585948593653232105496219664959865859492636532854186312130321054962196639561958194985364536152653265936392859163902130321098539253215360928591905150312130321081949853925321535491539121303210))).map Grid.toRows)
private def box18909_10_gram57_run0 : Option (Grid 12) := box18909_10_gram57_run0Rows.map Grid.ofRows
private theorem box18909_10_gram57_run0_eq : (box18909_10_gram56_left.bind (run row18909Orientation.signs 32 0x9385986585948593653232105496219664959865859492636532854186312130321054962196639561958194985364536152653265936392859163902130321098539253215360928591905150312130321081949853925321535491539121303210)) = box18909_10_gram57_run0 := by decide +kernel

private def box18909_10_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram57_run0.bind (run row18909Orientation.signs 17 0x93859865859485936532321054962196649598658594926365328541863121303210))).map Grid.toRows)
private def box18909_10_gram57_run32 : Option (Grid 12) := box18909_10_gram57_run32Rows.map Grid.ofRows
private theorem box18909_10_gram57_run32_eq : (box18909_10_gram57_run0.bind (run row18909Orientation.signs 17 0x93859865859485936532321054962196649598658594926365328541863121303210)) = box18909_10_gram57_run32 := by decide +kernel

private theorem box18909_10_gram57_run : box18909_10_gram56_left.bind (run row18909Orientation.signs 49 0x9385986585948593653232105496219664959865859492636532854186312130321054962196639561958194985364536152653265936392859163902130321098539253215360928591905150312130321081949853925321535491539121303210) = box18909_10_gram57_run32 :=
  run_from_eq row18909Orientation.signs 32 17 0x9385986585948593653232105496219664959865859492636532854186312130321054962196639561958194985364536152653265936392859163902130321098539253215360928591905150312130321081949853925321535491539121303210 box18909_10_gram57_run0_eq (box18909_10_gram57_run32_eq)

def box18909_10_gram57 : Tree 12 := .close 49 0x9385986585948593653232105496219664959865859492636532854186312130321054962196639561958194985364536152653265936392859163902130321098539253215360928591905150312130321081949853925321535491539121303210
private theorem box18909_10_gram57_checked : box18909_10_gram57.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram56_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram57_run (by decide +kernel)

private def box18909_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram56_right.bind (run row18909Orientation.signs 11 0xa195a971a1956052a971a195a971a195a97575939051))).map Grid.toRows)
private def box18909_10_gram58_run0 : Option (Grid 12) := box18909_10_gram58_run0Rows.map Grid.ofRows
private theorem box18909_10_gram58_run0_eq : (box18909_10_gram56_right.bind (run row18909Orientation.signs 11 0xa195a971a1956052a971a195a971a195a97575939051)) = box18909_10_gram58_run0 := by decide +kernel

private theorem box18909_10_gram58_run : box18909_10_gram56_right.bind (run row18909Orientation.signs 11 0xa195a971a1956052a971a195a971a195a97575939051) = box18909_10_gram58_run0 :=
  box18909_10_gram58_run0_eq

private def box18909_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram58_run0 0 0 1 9 (39300769117403) false).map Grid.toRows)
private def box18909_10_gram58_left : Option (Grid 12) := box18909_10_gram58_leftRows.map Grid.ofRows
private theorem box18909_10_gram58_left_eq : splitChild? row18909Orientation.signs box18909_10_gram58_run0 0 0 1 9 (39300769117403) false = box18909_10_gram58_left := by decide +kernel

private def box18909_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram58_run0 0 0 1 9 (39300769117403) true).map Grid.toRows)
private def box18909_10_gram58_right : Option (Grid 12) := box18909_10_gram58_rightRows.map Grid.ofRows
private theorem box18909_10_gram58_right_eq : splitChild? row18909Orientation.signs box18909_10_gram58_run0 0 0 1 9 (39300769117403) true = box18909_10_gram58_right := by decide +kernel

private def box18909_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram58_left.bind (run row18909Orientation.signs 32 0x86baa6b8a8b6a895869598656532a691a971a67186319840321021966395a195619585949853925361526532a9719051405185415031639021303210a19561946593719321538143549153914391a97190316390))).map Grid.toRows)
private def box18909_10_gram59_run0 : Option (Grid 12) := box18909_10_gram59_run0Rows.map Grid.ofRows
private theorem box18909_10_gram59_run0_eq : (box18909_10_gram58_left.bind (run row18909Orientation.signs 32 0x86baa6b8a8b6a895869598656532a691a971a67186319840321021966395a195619585949853925361526532a9719051405185415031639021303210a19561946593719321538143549153914391a97190316390)) = box18909_10_gram59_run0 := by decide +kernel

private def box18909_10_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram59_run0.bind (run row18909Orientation.signs 10 0x86baa6b8a8b6a895869598656532a691a971a671))).map Grid.toRows)
private def box18909_10_gram59_run32 : Option (Grid 12) := box18909_10_gram59_run32Rows.map Grid.ofRows
private theorem box18909_10_gram59_run32_eq : (box18909_10_gram59_run0.bind (run row18909Orientation.signs 10 0x86baa6b8a8b6a895869598656532a691a971a671)) = box18909_10_gram59_run32 := by decide +kernel

private theorem box18909_10_gram59_run : box18909_10_gram58_left.bind (run row18909Orientation.signs 42 0x86baa6b8a8b6a895869598656532a691a971a67186319840321021966395a195619585949853925361526532a9719051405185415031639021303210a19561946593719321538143549153914391a97190316390) = box18909_10_gram59_run32 :=
  run_from_eq row18909Orientation.signs 32 10 0x86baa6b8a8b6a895869598656532a691a971a67186319840321021966395a195619585949853925361526532a9719051405185415031639021303210a19561946593719321538143549153914391a97190316390 box18909_10_gram59_run0_eq (box18909_10_gram59_run32_eq)

def box18909_10_gram59 : Tree 12 := .close 42 0x86baa6b8a8b6a895869598656532a691a971a67186319840321021966395a195619585949853925361526532a9719051405185415031639021303210a19561946593719321538143549153914391a97190316390
private theorem box18909_10_gram59_checked : box18909_10_gram59.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram58_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram59_run (by decide +kernel)

private def box18909_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram58_right.bind (run row18909Orientation.signs 15 0x219661956194645392536152653221303210659321535491539143916390))).map Grid.toRows)
private def box18909_10_gram60_run0 : Option (Grid 12) := box18909_10_gram60_run0Rows.map Grid.ofRows
private theorem box18909_10_gram60_run0_eq : (box18909_10_gram58_right.bind (run row18909Orientation.signs 15 0x219661956194645392536152653221303210659321535491539143916390)) = box18909_10_gram60_run0 := by decide +kernel

private theorem box18909_10_gram60_run : box18909_10_gram58_right.bind (run row18909Orientation.signs 15 0x219661956194645392536152653221303210659321535491539143916390) = box18909_10_gram60_run0 :=
  box18909_10_gram60_run0_eq

def box18909_10_gram60 : Tree 12 := .close 15 0x219661956194645392536152653221303210659321535491539143916390
private theorem box18909_10_gram60_checked : box18909_10_gram60.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram58_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram60_run (by decide +kernel)

def box18909_10_gram58 : Tree 12 := .split 11 0xa195a971a1956052a971a195a971a195a97575939051 1 9 (39300769117403) box18909_10_gram59 box18909_10_gram60
private theorem box18909_10_gram58_checked : box18909_10_gram58.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram56_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram58_run box18909_10_gram58_left_eq box18909_10_gram58_right_eq box18909_10_gram59_checked box18909_10_gram60_checked

def box18909_10_gram56 : Tree 12 := .split 9 0x215375918541503163977193539143919031 5 9 (13276215613997) box18909_10_gram57 box18909_10_gram58
private theorem box18909_10_gram56_checked : box18909_10_gram56.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram55_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram56_run box18909_10_gram56_left_eq box18909_10_gram56_right_eq box18909_10_gram57_checked box18909_10_gram58_checked

private def box18909_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram55_right.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_10_gram61_run0 : Option (Grid 12) := box18909_10_gram61_run0Rows.map Grid.ofRows
private theorem box18909_10_gram61_run0_eq : (box18909_10_gram55_right.bind (run row18909Orientation.signs 1 0x9031)) = box18909_10_gram61_run0 := by decide +kernel

private theorem box18909_10_gram61_run : box18909_10_gram55_right.bind (run row18909Orientation.signs 1 0x9031) = box18909_10_gram61_run0 :=
  box18909_10_gram61_run0_eq

private def box18909_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram61_run0 0 0 5 9 (13276215613997) false).map Grid.toRows)
private def box18909_10_gram61_left : Option (Grid 12) := box18909_10_gram61_leftRows.map Grid.ofRows
private theorem box18909_10_gram61_left_eq : splitChild? row18909Orientation.signs box18909_10_gram61_run0 0 0 5 9 (13276215613997) false = box18909_10_gram61_left := by decide +kernel

private def box18909_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram61_run0 0 0 5 9 (13276215613997) true).map Grid.toRows)
private def box18909_10_gram61_right : Option (Grid 12) := box18909_10_gram61_rightRows.map Grid.ofRows
private theorem box18909_10_gram61_right_eq : splitChild? row18909Orientation.signs box18909_10_gram61_run0 0 0 5 9 (13276215613997) true = box18909_10_gram61_right := by decide +kernel

private def box18909_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram61_left.bind (run row18909Orientation.signs 26 0x21536172769121303210729692537253215361727691213032107296769361937253215363926390609243517593925354915391))).map Grid.toRows)
private def box18909_10_gram62_run0 : Option (Grid 12) := box18909_10_gram62_run0Rows.map Grid.ofRows
private theorem box18909_10_gram62_run0_eq : (box18909_10_gram61_left.bind (run row18909Orientation.signs 26 0x21536172769121303210729692537253215361727691213032107296769361937253215363926390609243517593925354915391)) = box18909_10_gram62_run0 := by decide +kernel

private theorem box18909_10_gram62_run : box18909_10_gram61_left.bind (run row18909Orientation.signs 26 0x21536172769121303210729692537253215361727691213032107296769361937253215363926390609243517593925354915391) = box18909_10_gram62_run0 :=
  box18909_10_gram62_run0_eq

private def box18909_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram62_run0 0 0 1 9 (39300769117403) false).map Grid.toRows)
private def box18909_10_gram62_left : Option (Grid 12) := box18909_10_gram62_leftRows.map Grid.ofRows
private theorem box18909_10_gram62_left_eq : splitChild? row18909Orientation.signs box18909_10_gram62_run0 0 0 1 9 (39300769117403) false = box18909_10_gram62_left := by decide +kernel

private def box18909_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram62_run0 0 0 1 9 (39300769117403) true).map Grid.toRows)
private def box18909_10_gram62_right : Option (Grid 12) := box18909_10_gram62_rightRows.map Grid.ofRows
private theorem box18909_10_gram62_right_eq : splitChild? row18909Orientation.signs box18909_10_gram62_run0 0 0 1 9 (39300769117403) true = box18909_10_gram62_right := by decide +kernel

private def box18909_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram62_left.bind (run row18909Orientation.signs 32 0x534253414321428021303210829642962196869564956195986585949253983265328231213032105496829621968695619586948594819498539253653285419840213032102196649563956195819498539253653265916491905140518541503121303210219661956194814365326591549153914391903121303210))).map Grid.toRows)
private def box18909_10_gram63_run0 : Option (Grid 12) := box18909_10_gram63_run0Rows.map Grid.ofRows
private theorem box18909_10_gram63_run0_eq : (box18909_10_gram62_left.bind (run row18909Orientation.signs 32 0x534253414321428021303210829642962196869564956195986585949253983265328231213032105496829621968695619586948594819498539253653285419840213032102196649563956195819498539253653265916491905140518541503121303210219661956194814365326591549153914391903121303210)) = box18909_10_gram63_run0 := by decide +kernel

private def box18909_10_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram63_run0.bind (run row18909Orientation.signs 31 0x5342534143214280213032108296429621968695649561959865859492539832653282312130321054968296219686956195869485948194985392536532))).map Grid.toRows)
private def box18909_10_gram63_run32 : Option (Grid 12) := box18909_10_gram63_run32Rows.map Grid.ofRows
private theorem box18909_10_gram63_run32_eq : (box18909_10_gram63_run0.bind (run row18909Orientation.signs 31 0x5342534143214280213032108296429621968695649561959865859492539832653282312130321054968296219686956195869485948194985392536532)) = box18909_10_gram63_run32 := by decide +kernel

private theorem box18909_10_gram63_run : box18909_10_gram62_left.bind (run row18909Orientation.signs 63 0x534253414321428021303210829642962196869564956195986585949253983265328231213032105496829621968695619586948594819498539253653285419840213032102196649563956195819498539253653265916491905140518541503121303210219661956194814365326591549153914391903121303210) = box18909_10_gram63_run32 :=
  run_from_eq row18909Orientation.signs 32 31 0x534253414321428021303210829642962196869564956195986585949253983265328231213032105496829621968695619586948594819498539253653285419840213032102196649563956195819498539253653265916491905140518541503121303210219661956194814365326591549153914391903121303210 box18909_10_gram63_run0_eq (box18909_10_gram63_run32_eq)

def box18909_10_gram63 : Tree 12 := .close 63 0x534253414321428021303210829642962196869564956195986585949253983265328231213032105496829621968695619586948594819498539253653285419840213032102196649563956195819498539253653265916491905140518541503121303210219661956194814365326591549153914391903121303210
private theorem box18909_10_gram63_checked : box18909_10_gram63.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram62_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram63_run (by decide +kernel)

private def box18909_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram62_right.bind (run row18909Orientation.signs 17 0x92719261726176212130321021966194649372937193725361726352769165915391))).map Grid.toRows)
private def box18909_10_gram64_run0 : Option (Grid 12) := box18909_10_gram64_run0Rows.map Grid.ofRows
private theorem box18909_10_gram64_run0_eq : (box18909_10_gram62_right.bind (run row18909Orientation.signs 17 0x92719261726176212130321021966194649372937193725361726352769165915391)) = box18909_10_gram64_run0 := by decide +kernel

private theorem box18909_10_gram64_run : box18909_10_gram62_right.bind (run row18909Orientation.signs 17 0x92719261726176212130321021966194649372937193725361726352769165915391) = box18909_10_gram64_run0 :=
  box18909_10_gram64_run0_eq

def box18909_10_gram64 : Tree 12 := .close 17 0x92719261726176212130321021966194649372937193725361726352769165915391
private theorem box18909_10_gram64_checked : box18909_10_gram64.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram62_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram64_run (by decide +kernel)

def box18909_10_gram62 : Tree 12 := .split 26 0x21536172769121303210729692537253215361727691213032107296769361937253215363926390609243517593925354915391 1 9 (39300769117403) box18909_10_gram63 box18909_10_gram64
private theorem box18909_10_gram62_checked : box18909_10_gram62.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram61_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram62_run box18909_10_gram62_left_eq box18909_10_gram62_right_eq box18909_10_gram63_checked box18909_10_gram64_checked

private theorem box18909_10_gram65_run : box18909_10_gram61_right.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram61_right :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram61_right

private def box18909_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram61_right 0 0 1 9 (39300769117403) false).map Grid.toRows)
private def box18909_10_gram65_left : Option (Grid 12) := box18909_10_gram65_leftRows.map Grid.ofRows
private theorem box18909_10_gram65_left_eq : splitChild? row18909Orientation.signs box18909_10_gram61_right 0 0 1 9 (39300769117403) false = box18909_10_gram65_left := by decide +kernel

private def box18909_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram61_right 0 0 1 9 (39300769117403) true).map Grid.toRows)
private def box18909_10_gram65_right : Option (Grid 12) := box18909_10_gram65_rightRows.map Grid.ofRows
private theorem box18909_10_gram65_right_eq : splitChild? row18909Orientation.signs box18909_10_gram61_right 0 0 1 9 (39300769117403) true = box18909_10_gram65_right := by decide +kernel

private def box18909_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram65_left.bind (run row18909Orientation.signs 32 0x9853986285328296869586739853925365327691854182319840854021303210219663956195819487939853925361526532405185415021984021303210819465939853215363929051405185415031502163902130321061947193925321538143549153914391))).map Grid.toRows)
private def box18909_10_gram66_run0 : Option (Grid 12) := box18909_10_gram66_run0Rows.map Grid.ofRows
private theorem box18909_10_gram66_run0_eq : (box18909_10_gram65_left.bind (run row18909Orientation.signs 32 0x9853986285328296869586739853925365327691854182319840854021303210219663956195819487939853925361526532405185415021984021303210819465939853215363929051405185415031502163902130321061947193925321538143549153914391)) = box18909_10_gram66_run0 := by decide +kernel

private def box18909_10_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram66_run0.bind (run row18909Orientation.signs 20 0x98539862853282968695867398539253653276918541823198408540213032102196639561958194))).map Grid.toRows)
private def box18909_10_gram66_run32 : Option (Grid 12) := box18909_10_gram66_run32Rows.map Grid.ofRows
private theorem box18909_10_gram66_run32_eq : (box18909_10_gram66_run0.bind (run row18909Orientation.signs 20 0x98539862853282968695867398539253653276918541823198408540213032102196639561958194)) = box18909_10_gram66_run32 := by decide +kernel

private theorem box18909_10_gram66_run : box18909_10_gram65_left.bind (run row18909Orientation.signs 52 0x9853986285328296869586739853925365327691854182319840854021303210219663956195819487939853925361526532405185415021984021303210819465939853215363929051405185415031502163902130321061947193925321538143549153914391) = box18909_10_gram66_run32 :=
  run_from_eq row18909Orientation.signs 32 20 0x9853986285328296869586739853925365327691854182319840854021303210219663956195819487939853925361526532405185415021984021303210819465939853215363929051405185415031502163902130321061947193925321538143549153914391 box18909_10_gram66_run0_eq (box18909_10_gram66_run32_eq)

def box18909_10_gram66 : Tree 12 := .close 52 0x9853986285328296869586739853925365327691854182319840854021303210219663956195819487939853925361526532405185415021984021303210819465939853215363929051405185415031502163902130321061947193925321538143549153914391
private theorem box18909_10_gram66_checked : box18909_10_gram66.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram65_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram66_run (by decide +kernel)

private def box18909_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram65_right.bind (run row18909Orientation.signs 24 0x219661956194645392536532639121303210219661946593649361936392439163903210439592532153549153919051))).map Grid.toRows)
private def box18909_10_gram67_run0 : Option (Grid 12) := box18909_10_gram67_run0Rows.map Grid.ofRows
private theorem box18909_10_gram67_run0_eq : (box18909_10_gram65_right.bind (run row18909Orientation.signs 24 0x219661956194645392536532639121303210219661946593649361936392439163903210439592532153549153919051)) = box18909_10_gram67_run0 := by decide +kernel

private theorem box18909_10_gram67_run : box18909_10_gram65_right.bind (run row18909Orientation.signs 24 0x219661956194645392536532639121303210219661946593649361936392439163903210439592532153549153919051) = box18909_10_gram67_run0 :=
  box18909_10_gram67_run0_eq

def box18909_10_gram67 : Tree 12 := .close 24 0x219661956194645392536532639121303210219661946593649361936392439163903210439592532153549153919051
private theorem box18909_10_gram67_checked : box18909_10_gram67.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram65_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram67_run (by decide +kernel)

def box18909_10_gram65 : Tree 12 := .split 0 0x0 1 9 (39300769117403) box18909_10_gram66 box18909_10_gram67
private theorem box18909_10_gram65_checked : box18909_10_gram65.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram61_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram65_run box18909_10_gram65_left_eq box18909_10_gram65_right_eq box18909_10_gram66_checked box18909_10_gram67_checked

def box18909_10_gram61 : Tree 12 := .split 1 0x9031 5 9 (13276215613997) box18909_10_gram62 box18909_10_gram65
private theorem box18909_10_gram61_checked : box18909_10_gram61.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram55_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram61_run box18909_10_gram61_left_eq box18909_10_gram61_right_eq box18909_10_gram62_checked box18909_10_gram65_checked

def box18909_10_gram55 : Tree 12 := .split 2 0x61945491 3 9 (-81581350341830) box18909_10_gram56 box18909_10_gram61
private theorem box18909_10_gram55_checked : box18909_10_gram55.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram54_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram55_run box18909_10_gram55_left_eq box18909_10_gram55_right_eq box18909_10_gram56_checked box18909_10_gram61_checked

private def box18909_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram54_right.bind (run row18909Orientation.signs 8 0x43519051503192532153549153919351))).map Grid.toRows)
private def box18909_10_gram68_run0 : Option (Grid 12) := box18909_10_gram68_run0Rows.map Grid.ofRows
private theorem box18909_10_gram68_run0_eq : (box18909_10_gram54_right.bind (run row18909Orientation.signs 8 0x43519051503192532153549153919351)) = box18909_10_gram68_run0 := by decide +kernel

private theorem box18909_10_gram68_run : box18909_10_gram54_right.bind (run row18909Orientation.signs 8 0x43519051503192532153549153919351) = box18909_10_gram68_run0 :=
  box18909_10_gram68_run0_eq

private def box18909_10_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram68_run0 0 0 3 9 (-80818292457462) false).map Grid.toRows)
private def box18909_10_gram68_left : Option (Grid 12) := box18909_10_gram68_leftRows.map Grid.ofRows
private theorem box18909_10_gram68_left_eq : splitChild? row18909Orientation.signs box18909_10_gram68_run0 0 0 3 9 (-80818292457462) false = box18909_10_gram68_left := by decide +kernel

private def box18909_10_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram68_run0 0 0 3 9 (-80818292457462) true).map Grid.toRows)
private def box18909_10_gram68_right : Option (Grid 12) := box18909_10_gram68_rightRows.map Grid.ofRows
private theorem box18909_10_gram68_right_eq : splitChild? row18909Orientation.signs box18909_10_gram68_run0 0 0 3 9 (-80818292457462) true = box18909_10_gram68_right := by decide +kernel

private def box18909_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram68_left.bind (run row18909Orientation.signs 19 0x6532639132102196659461946493619363925491543163909253915360925391439195319031))).map Grid.toRows)
private def box18909_10_gram69_run0 : Option (Grid 12) := box18909_10_gram69_run0Rows.map Grid.ofRows
private theorem box18909_10_gram69_run0_eq : (box18909_10_gram68_left.bind (run row18909Orientation.signs 19 0x6532639132102196659461946493619363925491543163909253915360925391439195319031)) = box18909_10_gram69_run0 := by decide +kernel

private theorem box18909_10_gram69_run : box18909_10_gram68_left.bind (run row18909Orientation.signs 19 0x6532639132102196659461946493619363925491543163909253915360925391439195319031) = box18909_10_gram69_run0 :=
  box18909_10_gram69_run0_eq

def box18909_10_gram69 : Tree 12 := .close 19 0x6532639132102196659461946493619363925491543163909253915360925391439195319031
private theorem box18909_10_gram69_checked : box18909_10_gram69.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram68_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram69_run (by decide +kernel)

private def box18909_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram68_right.bind (run row18909Orientation.signs 20 0x91656194645361526532659163916194659364936193639263903210925321536092903121303210))).map Grid.toRows)
private def box18909_10_gram70_run0 : Option (Grid 12) := box18909_10_gram70_run0Rows.map Grid.ofRows
private theorem box18909_10_gram70_run0_eq : (box18909_10_gram68_right.bind (run row18909Orientation.signs 20 0x91656194645361526532659163916194659364936193639263903210925321536092903121303210)) = box18909_10_gram70_run0 := by decide +kernel

private theorem box18909_10_gram70_run : box18909_10_gram68_right.bind (run row18909Orientation.signs 20 0x91656194645361526532659163916194659364936193639263903210925321536092903121303210) = box18909_10_gram70_run0 :=
  box18909_10_gram70_run0_eq

def box18909_10_gram70 : Tree 12 := .close 20 0x91656194645361526532659163916194659364936193639263903210925321536092903121303210
private theorem box18909_10_gram70_checked : box18909_10_gram70.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram68_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram70_run (by decide +kernel)

def box18909_10_gram68 : Tree 12 := .split 8 0x43519051503192532153549153919351 3 9 (-80818292457462) box18909_10_gram69 box18909_10_gram70
private theorem box18909_10_gram68_checked : box18909_10_gram68.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram54_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram68_run box18909_10_gram68_left_eq box18909_10_gram68_right_eq box18909_10_gram69_checked box18909_10_gram70_checked

def box18909_10_gram54 : Tree 12 := .split 0 0x0 1 9 (54195819370557) box18909_10_gram55 box18909_10_gram68
theorem box18909_10_gram54_checked : box18909_10_gram54.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram53_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram54_run box18909_10_gram54_left_eq box18909_10_gram54_right_eq box18909_10_gram55_checked box18909_10_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
