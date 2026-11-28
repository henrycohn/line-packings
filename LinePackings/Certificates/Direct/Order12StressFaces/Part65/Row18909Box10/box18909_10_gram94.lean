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
private theorem box18909_10_gram94_run : box18909_10_gram52_right.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram52_right :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram52_right

private def box18909_10_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram52_right 0 0 5 9 (30519792312927) false).map Grid.toRows)
private def box18909_10_gram94_left : Option (Grid 12) := box18909_10_gram94_leftRows.map Grid.ofRows
private theorem box18909_10_gram94_left_eq : splitChild? row18909Orientation.signs box18909_10_gram52_right 0 0 5 9 (30519792312927) false = box18909_10_gram94_left := by decide +kernel

private def box18909_10_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram52_right 0 0 5 9 (30519792312927) true).map Grid.toRows)
private def box18909_10_gram94_right : Option (Grid 12) := box18909_10_gram94_rightRows.map Grid.ofRows
private theorem box18909_10_gram94_right_eq : splitChild? row18909Orientation.signs box18909_10_gram52_right 0 0 5 9 (30519792312927) true = box18909_10_gram94_right := by decide +kernel

private theorem box18909_10_gram95_run : box18909_10_gram94_left.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram94_left :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram94_left

private def box18909_10_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram94_left 0 0 1 9 (54195819370557) false).map Grid.toRows)
private def box18909_10_gram95_left : Option (Grid 12) := box18909_10_gram95_leftRows.map Grid.ofRows
private theorem box18909_10_gram95_left_eq : splitChild? row18909Orientation.signs box18909_10_gram94_left 0 0 1 9 (54195819370557) false = box18909_10_gram95_left := by decide +kernel

private def box18909_10_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram94_left 0 0 1 9 (54195819370557) true).map Grid.toRows)
private def box18909_10_gram95_right : Option (Grid 12) := box18909_10_gram95_rightRows.map Grid.ofRows
private theorem box18909_10_gram95_right_eq : splitChild? row18909Orientation.signs box18909_10_gram94_left 0 0 1 9 (54195819370557) true = box18909_10_gram95_right := by decide +kernel

private def box18909_10_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram95_left.bind (run row18909Orientation.signs 2 0x61945391))).map Grid.toRows)
private def box18909_10_gram96_run0 : Option (Grid 12) := box18909_10_gram96_run0Rows.map Grid.ofRows
private theorem box18909_10_gram96_run0_eq : (box18909_10_gram95_left.bind (run row18909Orientation.signs 2 0x61945391)) = box18909_10_gram96_run0 := by decide +kernel

private theorem box18909_10_gram96_run : box18909_10_gram95_left.bind (run row18909Orientation.signs 2 0x61945391) = box18909_10_gram96_run0 :=
  box18909_10_gram96_run0_eq

private def box18909_10_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram96_run0 0 0 3 9 (-43464262690110) false).map Grid.toRows)
private def box18909_10_gram96_left : Option (Grid 12) := box18909_10_gram96_leftRows.map Grid.ofRows
private theorem box18909_10_gram96_left_eq : splitChild? row18909Orientation.signs box18909_10_gram96_run0 0 0 3 9 (-43464262690110) false = box18909_10_gram96_left := by decide +kernel

private def box18909_10_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram96_run0 0 0 3 9 (-43464262690110) true).map Grid.toRows)
private def box18909_10_gram96_right : Option (Grid 12) := box18909_10_gram96_rightRows.map Grid.ofRows
private theorem box18909_10_gram96_right_eq : splitChild? row18909Orientation.signs box18909_10_gram96_run0 0 0 3 9 (-43464262690110) true = box18909_10_gram96_right := by decide +kernel

private def box18909_10_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram96_left.bind (run row18909Orientation.signs 5 0x63906092925363979031))).map Grid.toRows)
private def box18909_10_gram97_run0 : Option (Grid 12) := box18909_10_gram97_run0Rows.map Grid.ofRows
private theorem box18909_10_gram97_run0_eq : (box18909_10_gram96_left.bind (run row18909Orientation.signs 5 0x63906092925363979031)) = box18909_10_gram97_run0 := by decide +kernel

private theorem box18909_10_gram97_run : box18909_10_gram96_left.bind (run row18909Orientation.signs 5 0x63906092925363979031) = box18909_10_gram97_run0 :=
  box18909_10_gram97_run0_eq

private def box18909_10_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram97_run0 0 0 5 9 (13276215613997) false).map Grid.toRows)
private def box18909_10_gram97_left : Option (Grid 12) := box18909_10_gram97_leftRows.map Grid.ofRows
private theorem box18909_10_gram97_left_eq : splitChild? row18909Orientation.signs box18909_10_gram97_run0 0 0 5 9 (13276215613997) false = box18909_10_gram97_left := by decide +kernel

private def box18909_10_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram97_run0 0 0 5 9 (13276215613997) true).map Grid.toRows)
private def box18909_10_gram97_right : Option (Grid 12) := box18909_10_gram97_rightRows.map Grid.ofRows
private theorem box18909_10_gram97_right_eq : splitChild? row18909Orientation.signs box18909_10_gram97_run0 0 0 5 9 (13276215613997) true = box18909_10_gram97_right := by decide +kernel

private def box18909_10_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram97_left.bind (run row18909Orientation.signs 19 0x6172769121303210215361727691769372936193925372536392321043959253215354915391))).map Grid.toRows)
private def box18909_10_gram98_run0 : Option (Grid 12) := box18909_10_gram98_run0Rows.map Grid.ofRows
private theorem box18909_10_gram98_run0_eq : (box18909_10_gram97_left.bind (run row18909Orientation.signs 19 0x6172769121303210215361727691769372936193925372536392321043959253215354915391)) = box18909_10_gram98_run0 := by decide +kernel

private theorem box18909_10_gram98_run : box18909_10_gram97_left.bind (run row18909Orientation.signs 19 0x6172769121303210215361727691769372936193925372536392321043959253215354915391) = box18909_10_gram98_run0 :=
  box18909_10_gram98_run0_eq

private def box18909_10_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram98_run0 0 0 1 9 (39300769117403) false).map Grid.toRows)
private def box18909_10_gram98_left : Option (Grid 12) := box18909_10_gram98_leftRows.map Grid.ofRows
private theorem box18909_10_gram98_left_eq : splitChild? row18909Orientation.signs box18909_10_gram98_run0 0 0 1 9 (39300769117403) false = box18909_10_gram98_left := by decide +kernel

private def box18909_10_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram98_run0 0 0 1 9 (39300769117403) true).map Grid.toRows)
private def box18909_10_gram98_right : Option (Grid 12) := box18909_10_gram98_rightRows.map Grid.ofRows
private theorem box18909_10_gram98_right_eq : splitChild? row18909Orientation.signs box18909_10_gram98_run0 0 0 1 9 (39300769117403) true = box18909_10_gram98_right := by decide +kernel

private def box18909_10_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram98_left.bind (run row18909Orientation.signs 32 0x428082969832823142318640321082964296869586948194985392532153653260329840854032106495639565326491905140515021213032102153617276916591729143518541503121303210215354915391))).map Grid.toRows)
private def box18909_10_gram99_run0 : Option (Grid 12) := box18909_10_gram99_run0Rows.map Grid.ofRows
private theorem box18909_10_gram99_run0_eq : (box18909_10_gram98_left.bind (run row18909Orientation.signs 32 0x428082969832823142318640321082964296869586948194985392532153653260329840854032106495639565326491905140515021213032102153617276916591729143518541503121303210215354915391)) = box18909_10_gram99_run0 := by decide +kernel

private def box18909_10_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram99_run0.bind (run row18909Orientation.signs 10 0x4280829698328231423186403210829642968695))).map Grid.toRows)
private def box18909_10_gram99_run32 : Option (Grid 12) := box18909_10_gram99_run32Rows.map Grid.ofRows
private theorem box18909_10_gram99_run32_eq : (box18909_10_gram99_run0.bind (run row18909Orientation.signs 10 0x4280829698328231423186403210829642968695)) = box18909_10_gram99_run32 := by decide +kernel

private theorem box18909_10_gram99_run : box18909_10_gram98_left.bind (run row18909Orientation.signs 42 0x428082969832823142318640321082964296869586948194985392532153653260329840854032106495639565326491905140515021213032102153617276916591729143518541503121303210215354915391) = box18909_10_gram99_run32 :=
  run_from_eq row18909Orientation.signs 32 10 0x428082969832823142318640321082964296869586948194985392532153653260329840854032106495639565326491905140515021213032102153617276916591729143518541503121303210215354915391 box18909_10_gram99_run0_eq (box18909_10_gram99_run32_eq)

def box18909_10_gram99 : Tree 12 := .close 42 0x428082969832823142318640321082964296869586948194985392532153653260329840854032106495639565326491905140515021213032102153617276916591729143518541503121303210215354915391
private theorem box18909_10_gram99_checked : box18909_10_gram99.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram98_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram99_run (by decide +kernel)

private def box18909_10_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram98_right.bind (run row18909Orientation.signs 13 0x6152653265916391213032102196619464936172769163915391))).map Grid.toRows)
private def box18909_10_gram100_run0 : Option (Grid 12) := box18909_10_gram100_run0Rows.map Grid.ofRows
private theorem box18909_10_gram100_run0_eq : (box18909_10_gram98_right.bind (run row18909Orientation.signs 13 0x6152653265916391213032102196619464936172769163915391)) = box18909_10_gram100_run0 := by decide +kernel

private theorem box18909_10_gram100_run : box18909_10_gram98_right.bind (run row18909Orientation.signs 13 0x6152653265916391213032102196619464936172769163915391) = box18909_10_gram100_run0 :=
  box18909_10_gram100_run0_eq

def box18909_10_gram100 : Tree 12 := .close 13 0x6152653265916391213032102196619464936172769163915391
private theorem box18909_10_gram100_checked : box18909_10_gram100.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram98_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram100_run (by decide +kernel)

def box18909_10_gram98 : Tree 12 := .split 19 0x6172769121303210215361727691769372936193925372536392321043959253215354915391 1 9 (39300769117403) box18909_10_gram99 box18909_10_gram100
private theorem box18909_10_gram98_checked : box18909_10_gram98.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram97_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram98_run box18909_10_gram98_left_eq box18909_10_gram98_right_eq box18909_10_gram99_checked box18909_10_gram100_checked

private def box18909_10_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram97_right.bind (run row18909Orientation.signs 25 0x2153617272939253769161926172769172913210429672936193765392532153639221303210439592537253215354915391))).map Grid.toRows)
private def box18909_10_gram101_run0 : Option (Grid 12) := box18909_10_gram101_run0Rows.map Grid.ofRows
private theorem box18909_10_gram101_run0_eq : (box18909_10_gram97_right.bind (run row18909Orientation.signs 25 0x2153617272939253769161926172769172913210429672936193765392532153639221303210439592537253215354915391)) = box18909_10_gram101_run0 := by decide +kernel

private theorem box18909_10_gram101_run : box18909_10_gram97_right.bind (run row18909Orientation.signs 25 0x2153617272939253769161926172769172913210429672936193765392532153639221303210439592537253215354915391) = box18909_10_gram101_run0 :=
  box18909_10_gram101_run0_eq

private def box18909_10_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram101_run0 0 0 1 9 (39300769117403) false).map Grid.toRows)
private def box18909_10_gram101_left : Option (Grid 12) := box18909_10_gram101_leftRows.map Grid.ofRows
private theorem box18909_10_gram101_left_eq : splitChild? row18909Orientation.signs box18909_10_gram101_run0 0 0 1 9 (39300769117403) false = box18909_10_gram101_left := by decide +kernel

private def box18909_10_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram101_run0 0 0 1 9 (39300769117403) true).map Grid.toRows)
private def box18909_10_gram101_right : Option (Grid 12) := box18909_10_gram101_rightRows.map Grid.ofRows
private theorem box18909_10_gram101_right_eq : splitChild? row18909Orientation.signs box18909_10_gram101_run0 0 0 1 9 (39300769117403) true = box18909_10_gram101_right := by decide +kernel

private def box18909_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram101_left.bind (run row18909Orientation.signs 32 0x2196618381436392617276914351925192314321865085402130321042966495653260326591649163919251405185415031502121303210619421536172769154915391))).map Grid.toRows)
private def box18909_10_gram102_run0 : Option (Grid 12) := box18909_10_gram102_run0Rows.map Grid.ofRows
private theorem box18909_10_gram102_run0_eq : (box18909_10_gram101_left.bind (run row18909Orientation.signs 32 0x2196618381436392617276914351925192314321865085402130321042966495653260326591649163919251405185415031502121303210619421536172769154915391)) = box18909_10_gram102_run0 := by decide +kernel

private def box18909_10_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram102_run0.bind (run row18909Orientation.signs 2 0x21966183))).map Grid.toRows)
private def box18909_10_gram102_run32 : Option (Grid 12) := box18909_10_gram102_run32Rows.map Grid.ofRows
private theorem box18909_10_gram102_run32_eq : (box18909_10_gram102_run0.bind (run row18909Orientation.signs 2 0x21966183)) = box18909_10_gram102_run32 := by decide +kernel

private theorem box18909_10_gram102_run : box18909_10_gram101_left.bind (run row18909Orientation.signs 34 0x2196618381436392617276914351925192314321865085402130321042966495653260326591649163919251405185415031502121303210619421536172769154915391) = box18909_10_gram102_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x2196618381436392617276914351925192314321865085402130321042966495653260326591649163919251405185415031502121303210619421536172769154915391 box18909_10_gram102_run0_eq (box18909_10_gram102_run32_eq)

def box18909_10_gram102 : Tree 12 := .close 34 0x2196618381436392617276914351925192314321865085402130321042966495653260326591649163919251405185415031502121303210619421536172769154915391
private theorem box18909_10_gram102_checked : box18909_10_gram102.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram101_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram102_run (by decide +kernel)

private def box18909_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram101_right.bind (run row18909Orientation.signs 12 0x219661949253647261727691749164915391423121303210))).map Grid.toRows)
private def box18909_10_gram103_run0 : Option (Grid 12) := box18909_10_gram103_run0Rows.map Grid.ofRows
private theorem box18909_10_gram103_run0_eq : (box18909_10_gram101_right.bind (run row18909Orientation.signs 12 0x219661949253647261727691749164915391423121303210)) = box18909_10_gram103_run0 := by decide +kernel

private theorem box18909_10_gram103_run : box18909_10_gram101_right.bind (run row18909Orientation.signs 12 0x219661949253647261727691749164915391423121303210) = box18909_10_gram103_run0 :=
  box18909_10_gram103_run0_eq

def box18909_10_gram103 : Tree 12 := .close 12 0x219661949253647261727691749164915391423121303210
private theorem box18909_10_gram103_checked : box18909_10_gram103.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram101_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram103_run (by decide +kernel)

def box18909_10_gram101 : Tree 12 := .split 25 0x2153617272939253769161926172769172913210429672936193765392532153639221303210439592537253215354915391 1 9 (39300769117403) box18909_10_gram102 box18909_10_gram103
private theorem box18909_10_gram101_checked : box18909_10_gram101.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram97_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram101_run box18909_10_gram101_left_eq box18909_10_gram101_right_eq box18909_10_gram102_checked box18909_10_gram103_checked

def box18909_10_gram97 : Tree 12 := .split 5 0x63906092925363979031 5 9 (13276215613997) box18909_10_gram98 box18909_10_gram101
private theorem box18909_10_gram97_checked : box18909_10_gram97.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram96_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram97_run box18909_10_gram97_left_eq box18909_10_gram97_right_eq box18909_10_gram98_checked box18909_10_gram101_checked

private def box18909_10_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram96_right.bind (run row18909Orientation.signs 32 0x21966194729392537253617276916491923121303210219661947293925372536172769164919231213032102196619472939253725361727691649192312130321021966194729392537253617276916491923121303210219661947293925372536172769164919231213032106194729372536172769164919231213032107293725361727691923121303210729361937653925372532153639274916390213032107193917390739253215353919031))).map Grid.toRows)
private def box18909_10_gram104_run0 : Option (Grid 12) := box18909_10_gram104_run0Rows.map Grid.ofRows
private theorem box18909_10_gram104_run0_eq : (box18909_10_gram96_right.bind (run row18909Orientation.signs 32 0x21966194729392537253617276916491923121303210219661947293925372536172769164919231213032102196619472939253725361727691649192312130321021966194729392537253617276916491923121303210219661947293925372536172769164919231213032106194729372536172769164919231213032107293725361727691923121303210729361937653925372532153639274916390213032107193917390739253215353919031)) = box18909_10_gram104_run0 := by decide +kernel

private def box18909_10_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram104_run0.bind (run row18909Orientation.signs 32 0x219661947293925372536172769164919231213032102196619472939253725361727691649192312130321021966194729392537253617276916491923121303210219661947293925372536172769164919231213032102196619472939253725361727691649192312130321061947293))).map Grid.toRows)
private def box18909_10_gram104_run32 : Option (Grid 12) := box18909_10_gram104_run32Rows.map Grid.ofRows
private theorem box18909_10_gram104_run32_eq : (box18909_10_gram104_run0.bind (run row18909Orientation.signs 32 0x219661947293925372536172769164919231213032102196619472939253725361727691649192312130321021966194729392537253617276916491923121303210219661947293925372536172769164919231213032102196619472939253725361727691649192312130321061947293)) = box18909_10_gram104_run32 := by decide +kernel

private def box18909_10_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram104_run32.bind (run row18909Orientation.signs 25 0x2196619472939253725361727691649192312130321021966194729392537253617276916491923121303210219661947293))).map Grid.toRows)
private def box18909_10_gram104_run64 : Option (Grid 12) := box18909_10_gram104_run64Rows.map Grid.ofRows
private theorem box18909_10_gram104_run64_eq : (box18909_10_gram104_run32.bind (run row18909Orientation.signs 25 0x2196619472939253725361727691649192312130321021966194729392537253617276916491923121303210219661947293)) = box18909_10_gram104_run64 := by decide +kernel

private theorem box18909_10_gram104_run : box18909_10_gram96_right.bind (run row18909Orientation.signs 89 0x21966194729392537253617276916491923121303210219661947293925372536172769164919231213032102196619472939253725361727691649192312130321021966194729392537253617276916491923121303210219661947293925372536172769164919231213032106194729372536172769164919231213032107293725361727691923121303210729361937653925372532153639274916390213032107193917390739253215353919031) = box18909_10_gram104_run64 :=
  run_from_eq row18909Orientation.signs 32 57 0x21966194729392537253617276916491923121303210219661947293925372536172769164919231213032102196619472939253725361727691649192312130321021966194729392537253617276916491923121303210219661947293925372536172769164919231213032106194729372536172769164919231213032107293725361727691923121303210729361937653925372532153639274916390213032107193917390739253215353919031 box18909_10_gram104_run0_eq (run_from_eq row18909Orientation.signs 32 25 0x219661947293925372536172769164919231213032102196619472939253725361727691649192312130321021966194729392537253617276916491923121303210219661947293925372536172769164919231213032102196619472939253725361727691649192312130321061947293 box18909_10_gram104_run32_eq (box18909_10_gram104_run64_eq))

private def box18909_10_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram104_run64 0 0 5 9 (13276215613997) false).map Grid.toRows)
private def box18909_10_gram104_left : Option (Grid 12) := box18909_10_gram104_leftRows.map Grid.ofRows
private theorem box18909_10_gram104_left_eq : splitChild? row18909Orientation.signs box18909_10_gram104_run64 0 0 5 9 (13276215613997) false = box18909_10_gram104_left := by decide +kernel

private def box18909_10_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram104_run64 0 0 5 9 (13276215613997) true).map Grid.toRows)
private def box18909_10_gram104_right : Option (Grid 12) := box18909_10_gram104_rightRows.map Grid.ofRows
private theorem box18909_10_gram104_right_eq : splitChild? row18909Orientation.signs box18909_10_gram104_run64 0 0 5 9 (13276215613997) true = box18909_10_gram104_right := by decide +kernel

private def box18909_10_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram104_left.bind (run row18909Orientation.signs 15 0x219664726172423121303210429643959375759372939253725354915391))).map Grid.toRows)
private def box18909_10_gram105_run0 : Option (Grid 12) := box18909_10_gram105_run0Rows.map Grid.ofRows
private theorem box18909_10_gram105_run0_eq : (box18909_10_gram104_left.bind (run row18909Orientation.signs 15 0x219664726172423121303210429643959375759372939253725354915391)) = box18909_10_gram105_run0 := by decide +kernel

private theorem box18909_10_gram105_run : box18909_10_gram104_left.bind (run row18909Orientation.signs 15 0x219664726172423121303210429643959375759372939253725354915391) = box18909_10_gram105_run0 :=
  box18909_10_gram105_run0_eq

private def box18909_10_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram105_run0 0 0 1 9 (40396490728930) false).map Grid.toRows)
private def box18909_10_gram105_left : Option (Grid 12) := box18909_10_gram105_leftRows.map Grid.ofRows
private theorem box18909_10_gram105_left_eq : splitChild? row18909Orientation.signs box18909_10_gram105_run0 0 0 1 9 (40396490728930) false = box18909_10_gram105_left := by decide +kernel

private def box18909_10_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram105_run0 0 0 1 9 (40396490728930) true).map Grid.toRows)
private def box18909_10_gram105_right : Option (Grid 12) := box18909_10_gram105_rightRows.map Grid.ofRows
private theorem box18909_10_gram105_right_eq : splitChild? row18909Orientation.signs box18909_10_gram105_run0 0 0 1 9 (40396490728930) true = box18909_10_gram105_right := by decide +kernel

private def box18909_10_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram105_left.bind (run row18909Orientation.signs 15 0x716272917261213032102196619471939253617276915391729121303210))).map Grid.toRows)
private def box18909_10_gram106_run0 : Option (Grid 12) := box18909_10_gram106_run0Rows.map Grid.ofRows
private theorem box18909_10_gram106_run0_eq : (box18909_10_gram105_left.bind (run row18909Orientation.signs 15 0x716272917261213032102196619471939253617276915391729121303210)) = box18909_10_gram106_run0 := by decide +kernel

private theorem box18909_10_gram106_run : box18909_10_gram105_left.bind (run row18909Orientation.signs 15 0x716272917261213032102196619471939253617276915391729121303210) = box18909_10_gram106_run0 :=
  box18909_10_gram106_run0_eq

def box18909_10_gram106 : Tree 12 := .close 15 0x716272917261213032102196619471939253617276915391729121303210
private theorem box18909_10_gram106_checked : box18909_10_gram106.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram105_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram106_run (by decide +kernel)

private def box18909_10_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram105_right.bind (run row18909Orientation.signs 2 0x21966194))).map Grid.toRows)
private def box18909_10_gram107_run0 : Option (Grid 12) := box18909_10_gram107_run0Rows.map Grid.ofRows
private theorem box18909_10_gram107_run0_eq : (box18909_10_gram105_right.bind (run row18909Orientation.signs 2 0x21966194)) = box18909_10_gram107_run0 := by decide +kernel

private theorem box18909_10_gram107_run : box18909_10_gram105_right.bind (run row18909Orientation.signs 2 0x21966194) = box18909_10_gram107_run0 :=
  box18909_10_gram107_run0_eq

def box18909_10_gram107 : Tree 12 := .close 2 0x21966194
private theorem box18909_10_gram107_checked : box18909_10_gram107.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram105_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram107_run (by decide +kernel)

def box18909_10_gram105 : Tree 12 := .split 15 0x219664726172423121303210429643959375759372939253725354915391 1 9 (40396490728930) box18909_10_gram106 box18909_10_gram107
private theorem box18909_10_gram105_checked : box18909_10_gram105.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram104_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram105_run box18909_10_gram105_left_eq box18909_10_gram105_right_eq box18909_10_gram106_checked box18909_10_gram107_checked

private def box18909_10_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram104_right.bind (run row18909Orientation.signs 28 0x3120219661949253647261729132769172919231423153212130321042962196439561947293925361727691649154915391923121303210))).map Grid.toRows)
private def box18909_10_gram108_run0 : Option (Grid 12) := box18909_10_gram108_run0Rows.map Grid.ofRows
private theorem box18909_10_gram108_run0_eq : (box18909_10_gram104_right.bind (run row18909Orientation.signs 28 0x3120219661949253647261729132769172919231423153212130321042962196439561947293925361727691649154915391923121303210)) = box18909_10_gram108_run0 := by decide +kernel

private theorem box18909_10_gram108_run : box18909_10_gram104_right.bind (run row18909Orientation.signs 28 0x3120219661949253647261729132769172919231423153212130321042962196439561947293925361727691649154915391923121303210) = box18909_10_gram108_run0 :=
  box18909_10_gram108_run0_eq

def box18909_10_gram108 : Tree 12 := .close 28 0x3120219661949253647261729132769172919231423153212130321042962196439561947293925361727691649154915391923121303210
private theorem box18909_10_gram108_checked : box18909_10_gram108.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram104_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram108_run (by decide +kernel)

def box18909_10_gram104 : Tree 12 := .split 89 0x21966194729392537253617276916491923121303210219661947293925372536172769164919231213032102196619472939253725361727691649192312130321021966194729392537253617276916491923121303210219661947293925372536172769164919231213032106194729372536172769164919231213032107293725361727691923121303210729361937653925372532153639274916390213032107193917390739253215353919031 5 9 (13276215613997) box18909_10_gram105 box18909_10_gram108
private theorem box18909_10_gram104_checked : box18909_10_gram104.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram96_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram104_run box18909_10_gram104_left_eq box18909_10_gram104_right_eq box18909_10_gram105_checked box18909_10_gram108_checked

def box18909_10_gram96 : Tree 12 := .split 2 0x61945391 3 9 (-43464262690110) box18909_10_gram97 box18909_10_gram104
private theorem box18909_10_gram96_checked : box18909_10_gram96.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram95_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram96_run box18909_10_gram96_left_eq box18909_10_gram96_right_eq box18909_10_gram97_checked box18909_10_gram104_checked

private def box18909_10_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram95_right.bind (run row18909Orientation.signs 9 0x213032109253215332104395215354915391))).map Grid.toRows)
private def box18909_10_gram109_run0 : Option (Grid 12) := box18909_10_gram109_run0Rows.map Grid.ofRows
private theorem box18909_10_gram109_run0_eq : (box18909_10_gram95_right.bind (run row18909Orientation.signs 9 0x213032109253215332104395215354915391)) = box18909_10_gram109_run0 := by decide +kernel

private theorem box18909_10_gram109_run : box18909_10_gram95_right.bind (run row18909Orientation.signs 9 0x213032109253215332104395215354915391) = box18909_10_gram109_run0 :=
  box18909_10_gram109_run0_eq

private def box18909_10_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram109_run0 0 0 3 9 (-43464262690110) false).map Grid.toRows)
private def box18909_10_gram109_left : Option (Grid 12) := box18909_10_gram109_leftRows.map Grid.ofRows
private theorem box18909_10_gram109_left_eq : splitChild? row18909Orientation.signs box18909_10_gram109_run0 0 0 3 9 (-43464262690110) false = box18909_10_gram109_left := by decide +kernel

private def box18909_10_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram109_run0 0 0 3 9 (-43464262690110) true).map Grid.toRows)
private def box18909_10_gram109_right : Option (Grid 12) := box18909_10_gram109_rightRows.map Grid.ofRows
private theorem box18909_10_gram109_right_eq : splitChild? row18909Orientation.signs box18909_10_gram109_run0 0 0 3 9 (-43464262690110) true = box18909_10_gram109_right := by decide +kernel

private def box18909_10_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram109_left.bind (run row18909Orientation.signs 32 0x326121303210219661946493619392636352659163916194659364936193635265913210619465936493619363926391213032106194649392532153639263903210925321536092539143919031))).map Grid.toRows)
private def box18909_10_gram110_run0 : Option (Grid 12) := box18909_10_gram110_run0Rows.map Grid.ofRows
private theorem box18909_10_gram110_run0_eq : (box18909_10_gram109_left.bind (run row18909Orientation.signs 32 0x326121303210219661946493619392636352659163916194659364936193635265913210619465936493619363926391213032106194649392532153639263903210925321536092539143919031)) = box18909_10_gram110_run0 := by decide +kernel

private def box18909_10_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram110_run0.bind (run row18909Orientation.signs 7 0x3261213032102196619464936193))).map Grid.toRows)
private def box18909_10_gram110_run32 : Option (Grid 12) := box18909_10_gram110_run32Rows.map Grid.ofRows
private theorem box18909_10_gram110_run32_eq : (box18909_10_gram110_run0.bind (run row18909Orientation.signs 7 0x3261213032102196619464936193)) = box18909_10_gram110_run32 := by decide +kernel

private theorem box18909_10_gram110_run : box18909_10_gram109_left.bind (run row18909Orientation.signs 39 0x326121303210219661946493619392636352659163916194659364936193635265913210619465936493619363926391213032106194649392532153639263903210925321536092539143919031) = box18909_10_gram110_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x326121303210219661946493619392636352659163916194659364936193635265913210619465936493619363926391213032106194649392532153639263903210925321536092539143919031 box18909_10_gram110_run0_eq (box18909_10_gram110_run32_eq)

def box18909_10_gram110 : Tree 12 := .close 39 0x326121303210219661946493619392636352659163916194659364936193635265913210619465936493619363926391213032106194649392532153639263903210925321536092539143919031
private theorem box18909_10_gram110_checked : box18909_10_gram110.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram109_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram110_run (by decide +kernel)

private def box18909_10_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram109_right.bind (run row18909Orientation.signs 14 0x63916194649361936392547163907193925360924391903121303210))).map Grid.toRows)
private def box18909_10_gram111_run0 : Option (Grid 12) := box18909_10_gram111_run0Rows.map Grid.ofRows
private theorem box18909_10_gram111_run0_eq : (box18909_10_gram109_right.bind (run row18909Orientation.signs 14 0x63916194649361936392547163907193925360924391903121303210)) = box18909_10_gram111_run0 := by decide +kernel

private theorem box18909_10_gram111_run : box18909_10_gram109_right.bind (run row18909Orientation.signs 14 0x63916194649361936392547163907193925360924391903121303210) = box18909_10_gram111_run0 :=
  box18909_10_gram111_run0_eq

private def box18909_10_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram111_run0 0 0 5 9 (13276215613997) false).map Grid.toRows)
private def box18909_10_gram111_left : Option (Grid 12) := box18909_10_gram111_leftRows.map Grid.ofRows
private theorem box18909_10_gram111_left_eq : splitChild? row18909Orientation.signs box18909_10_gram111_run0 0 0 5 9 (13276215613997) false = box18909_10_gram111_left := by decide +kernel

private def box18909_10_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram111_run0 0 0 5 9 (13276215613997) true).map Grid.toRows)
private def box18909_10_gram111_right : Option (Grid 12) := box18909_10_gram111_rightRows.map Grid.ofRows
private theorem box18909_10_gram111_right_eq : splitChild? row18909Orientation.signs box18909_10_gram111_run0 0 0 5 9 (13276215613997) true = box18909_10_gram111_right := by decide +kernel

private def box18909_10_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram111_left.bind (run row18909Orientation.signs 27 0x106363526152605265326591639132102196937561947593659364936193635253915031213032109375659475936593215354915391))).map Grid.toRows)
private def box18909_10_gram112_run0 : Option (Grid 12) := box18909_10_gram112_run0Rows.map Grid.ofRows
private theorem box18909_10_gram112_run0_eq : (box18909_10_gram111_left.bind (run row18909Orientation.signs 27 0x106363526152605265326591639132102196937561947593659364936193635253915031213032109375659475936593215354915391)) = box18909_10_gram112_run0 := by decide +kernel

private theorem box18909_10_gram112_run : box18909_10_gram111_left.bind (run row18909Orientation.signs 27 0x106363526152605265326591639132102196937561947593659364936193635253915031213032109375659475936593215354915391) = box18909_10_gram112_run0 :=
  box18909_10_gram112_run0_eq

def box18909_10_gram112 : Tree 12 := .close 27 0x106363526152605265326591639132102196937561947593659364936193635253915031213032109375659475936593215354915391
private theorem box18909_10_gram112_checked : box18909_10_gram112.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram111_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram112_run (by decide +kernel)

private def box18909_10_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram111_right.bind (run row18909Orientation.signs 22 0x3120219661956532639132102196619465936493619363526594649363526594659364939253635265915491))).map Grid.toRows)
private def box18909_10_gram113_run0 : Option (Grid 12) := box18909_10_gram113_run0Rows.map Grid.ofRows
private theorem box18909_10_gram113_run0_eq : (box18909_10_gram111_right.bind (run row18909Orientation.signs 22 0x3120219661956532639132102196619465936493619363526594649363526594659364939253635265915491)) = box18909_10_gram113_run0 := by decide +kernel

private theorem box18909_10_gram113_run : box18909_10_gram111_right.bind (run row18909Orientation.signs 22 0x3120219661956532639132102196619465936493619363526594649363526594659364939253635265915491) = box18909_10_gram113_run0 :=
  box18909_10_gram113_run0_eq

def box18909_10_gram113 : Tree 12 := .close 22 0x3120219661956532639132102196619465936493619363526594649363526594659364939253635265915491
private theorem box18909_10_gram113_checked : box18909_10_gram113.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram111_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram113_run (by decide +kernel)

def box18909_10_gram111 : Tree 12 := .split 14 0x63916194649361936392547163907193925360924391903121303210 5 9 (13276215613997) box18909_10_gram112 box18909_10_gram113
private theorem box18909_10_gram111_checked : box18909_10_gram111.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram109_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram111_run box18909_10_gram111_left_eq box18909_10_gram111_right_eq box18909_10_gram112_checked box18909_10_gram113_checked

def box18909_10_gram109 : Tree 12 := .split 9 0x213032109253215332104395215354915391 3 9 (-43464262690110) box18909_10_gram110 box18909_10_gram111
private theorem box18909_10_gram109_checked : box18909_10_gram109.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram95_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram109_run box18909_10_gram109_left_eq box18909_10_gram109_right_eq box18909_10_gram110_checked box18909_10_gram111_checked

def box18909_10_gram95 : Tree 12 := .split 0 0x0 1 9 (54195819370557) box18909_10_gram96 box18909_10_gram109
private theorem box18909_10_gram95_checked : box18909_10_gram95.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram94_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram95_run box18909_10_gram95_left_eq box18909_10_gram95_right_eq box18909_10_gram96_checked box18909_10_gram109_checked

private theorem box18909_10_gram114_run : box18909_10_gram94_right.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram94_right :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram94_right

private def box18909_10_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram94_right 0 0 1 9 (54195819370557) false).map Grid.toRows)
private def box18909_10_gram114_left : Option (Grid 12) := box18909_10_gram114_leftRows.map Grid.ofRows
private theorem box18909_10_gram114_left_eq : splitChild? row18909Orientation.signs box18909_10_gram94_right 0 0 1 9 (54195819370557) false = box18909_10_gram114_left := by decide +kernel

private def box18909_10_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram94_right 0 0 1 9 (54195819370557) true).map Grid.toRows)
private def box18909_10_gram114_right : Option (Grid 12) := box18909_10_gram114_rightRows.map Grid.ofRows
private theorem box18909_10_gram114_right_eq : splitChild? row18909Orientation.signs box18909_10_gram94_right 0 0 1 9 (54195819370557) true = box18909_10_gram114_right := by decide +kernel

private def box18909_10_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram114_left.bind (run row18909Orientation.signs 27 0x617276919253617276917291923121303210729361937653925321536392925192316390723021303210619421537491539190519031))).map Grid.toRows)
private def box18909_10_gram115_run0 : Option (Grid 12) := box18909_10_gram115_run0Rows.map Grid.ofRows
private theorem box18909_10_gram115_run0_eq : (box18909_10_gram114_left.bind (run row18909Orientation.signs 27 0x617276919253617276917291923121303210729361937653925321536392925192316390723021303210619421537491539190519031)) = box18909_10_gram115_run0 := by decide +kernel

private theorem box18909_10_gram115_run : box18909_10_gram114_left.bind (run row18909Orientation.signs 27 0x617276919253617276917291923121303210729361937653925321536392925192316390723021303210619421537491539190519031) = box18909_10_gram115_run0 :=
  box18909_10_gram115_run0_eq

private def box18909_10_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram115_run0 0 0 3 9 (-43464262690110) false).map Grid.toRows)
private def box18909_10_gram115_left : Option (Grid 12) := box18909_10_gram115_leftRows.map Grid.ofRows
private theorem box18909_10_gram115_left_eq : splitChild? row18909Orientation.signs box18909_10_gram115_run0 0 0 3 9 (-43464262690110) false = box18909_10_gram115_left := by decide +kernel

private def box18909_10_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram115_run0 0 0 3 9 (-43464262690110) true).map Grid.toRows)
private def box18909_10_gram115_right : Option (Grid 12) := box18909_10_gram115_rightRows.map Grid.ofRows
private theorem box18909_10_gram115_right_eq : splitChild? row18909Orientation.signs box18909_10_gram115_run0 0 0 3 9 (-43464262690110) true = box18909_10_gram115_right := by decide +kernel

private def box18909_10_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram115_left.bind (run row18909Orientation.signs 11 0x21939253617276913210213032106397729321939253))).map Grid.toRows)
private def box18909_10_gram116_run0 : Option (Grid 12) := box18909_10_gram116_run0Rows.map Grid.ofRows
private theorem box18909_10_gram116_run0_eq : (box18909_10_gram115_left.bind (run row18909Orientation.signs 11 0x21939253617276913210213032106397729321939253)) = box18909_10_gram116_run0 := by decide +kernel

private theorem box18909_10_gram116_run : box18909_10_gram115_left.bind (run row18909Orientation.signs 11 0x21939253617276913210213032106397729321939253) = box18909_10_gram116_run0 :=
  box18909_10_gram116_run0_eq

private def box18909_10_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram116_run0 0 0 5 9 (47763369011857) false).map Grid.toRows)
private def box18909_10_gram116_left : Option (Grid 12) := box18909_10_gram116_leftRows.map Grid.ofRows
private theorem box18909_10_gram116_left_eq : splitChild? row18909Orientation.signs box18909_10_gram116_run0 0 0 5 9 (47763369011857) false = box18909_10_gram116_left := by decide +kernel

private def box18909_10_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram116_run0 0 0 5 9 (47763369011857) true).map Grid.toRows)
private def box18909_10_gram116_right : Option (Grid 12) := box18909_10_gram116_rightRows.map Grid.ofRows
private theorem box18909_10_gram116_right_eq : splitChild? row18909Orientation.signs box18909_10_gram116_run0 0 0 5 9 (47763369011857) true = box18909_10_gram116_right := by decide +kernel

private def box18909_10_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram116_left.bind (run row18909Orientation.signs 32 0x829698539253854186318231865085402130321054932153814363926172603276919231432121303210429643955493729392532153639264726172743276916591405185415431923142314321502121303210429672939253215364726172769172919231423150312130321042964395729392532153649154915391923121303210))).map Grid.toRows)
private def box18909_10_gram117_run0 : Option (Grid 12) := box18909_10_gram117_run0Rows.map Grid.ofRows
private theorem box18909_10_gram117_run0_eq : (box18909_10_gram116_left.bind (run row18909Orientation.signs 32 0x829698539253854186318231865085402130321054932153814363926172603276919231432121303210429643955493729392532153639264726172743276916591405185415431923142314321502121303210429672939253215364726172769172919231423150312130321042964395729392532153649154915391923121303210)) = box18909_10_gram117_run0 := by decide +kernel

private def box18909_10_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram117_run0.bind (run row18909Orientation.signs 32 0x8296985392538541863182318650854021303210549321538143639261726032769192314321213032104296439554937293925321536392647261727432769165914051))).map Grid.toRows)
private def box18909_10_gram117_run32 : Option (Grid 12) := box18909_10_gram117_run32Rows.map Grid.ofRows
private theorem box18909_10_gram117_run32_eq : (box18909_10_gram117_run0.bind (run row18909Orientation.signs 32 0x8296985392538541863182318650854021303210549321538143639261726032769192314321213032104296439554937293925321536392647261727432769165914051)) = box18909_10_gram117_run32 := by decide +kernel

private def box18909_10_gram117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram117_run32.bind (run row18909Orientation.signs 2 0x82969853))).map Grid.toRows)
private def box18909_10_gram117_run64 : Option (Grid 12) := box18909_10_gram117_run64Rows.map Grid.ofRows
private theorem box18909_10_gram117_run64_eq : (box18909_10_gram117_run32.bind (run row18909Orientation.signs 2 0x82969853)) = box18909_10_gram117_run64 := by decide +kernel

private theorem box18909_10_gram117_run : box18909_10_gram116_left.bind (run row18909Orientation.signs 66 0x829698539253854186318231865085402130321054932153814363926172603276919231432121303210429643955493729392532153639264726172743276916591405185415431923142314321502121303210429672939253215364726172769172919231423150312130321042964395729392532153649154915391923121303210) = box18909_10_gram117_run64 :=
  run_from_eq row18909Orientation.signs 32 34 0x829698539253854186318231865085402130321054932153814363926172603276919231432121303210429643955493729392532153639264726172743276916591405185415431923142314321502121303210429672939253215364726172769172919231423150312130321042964395729392532153649154915391923121303210 box18909_10_gram117_run0_eq (run_from_eq row18909Orientation.signs 32 2 0x8296985392538541863182318650854021303210549321538143639261726032769192314321213032104296439554937293925321536392647261727432769165914051 box18909_10_gram117_run32_eq (box18909_10_gram117_run64_eq))

def box18909_10_gram117 : Tree 12 := .close 66 0x829698539253854186318231865085402130321054932153814363926172603276919231432121303210429643955493729392532153639264726172743276916591405185415431923142314321502121303210429672939253215364726172769172919231423150312130321042964395729392532153649154915391923121303210
private theorem box18909_10_gram117_checked : box18909_10_gram117.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram116_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram117_run (by decide +kernel)

private def box18909_10_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram116_right.bind (run row18909Orientation.signs 5 0x21966194913264919251))).map Grid.toRows)
private def box18909_10_gram118_run0 : Option (Grid 12) := box18909_10_gram118_run0Rows.map Grid.ofRows
private theorem box18909_10_gram118_run0_eq : (box18909_10_gram116_right.bind (run row18909Orientation.signs 5 0x21966194913264919251)) = box18909_10_gram118_run0 := by decide +kernel

private theorem box18909_10_gram118_run : box18909_10_gram116_right.bind (run row18909Orientation.signs 5 0x21966194913264919251) = box18909_10_gram118_run0 :=
  box18909_10_gram118_run0_eq

def box18909_10_gram118 : Tree 12 := .close 5 0x21966194913264919251
private theorem box18909_10_gram118_checked : box18909_10_gram118.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram116_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram118_run (by decide +kernel)

def box18909_10_gram116 : Tree 12 := .split 11 0x21939253617276913210213032106397729321939253 5 9 (47763369011857) box18909_10_gram117 box18909_10_gram118
private theorem box18909_10_gram116_checked : box18909_10_gram116.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram115_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram116_run box18909_10_gram116_left_eq box18909_10_gram116_right_eq box18909_10_gram117_checked box18909_10_gram118_checked

private def box18909_10_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram115_right.bind (run row18909Orientation.signs 10 0x2196619492536192913264915391923121303210))).map Grid.toRows)
private def box18909_10_gram119_run0 : Option (Grid 12) := box18909_10_gram119_run0Rows.map Grid.ofRows
private theorem box18909_10_gram119_run0_eq : (box18909_10_gram115_right.bind (run row18909Orientation.signs 10 0x2196619492536192913264915391923121303210)) = box18909_10_gram119_run0 := by decide +kernel

private theorem box18909_10_gram119_run : box18909_10_gram115_right.bind (run row18909Orientation.signs 10 0x2196619492536192913264915391923121303210) = box18909_10_gram119_run0 :=
  box18909_10_gram119_run0_eq

def box18909_10_gram119 : Tree 12 := .close 10 0x2196619492536192913264915391923121303210
private theorem box18909_10_gram119_checked : box18909_10_gram119.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram115_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram119_run (by decide +kernel)

def box18909_10_gram115 : Tree 12 := .split 27 0x617276919253617276917291923121303210729361937653925321536392925192316390723021303210619421537491539190519031 3 9 (-43464262690110) box18909_10_gram116 box18909_10_gram119
private theorem box18909_10_gram115_checked : box18909_10_gram115.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram114_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram115_run box18909_10_gram115_left_eq box18909_10_gram115_right_eq box18909_10_gram116_checked box18909_10_gram119_checked

private def box18909_10_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram114_right.bind (run row18909Orientation.signs 2 0x43955491))).map Grid.toRows)
private def box18909_10_gram120_run0 : Option (Grid 12) := box18909_10_gram120_run0Rows.map Grid.ofRows
private theorem box18909_10_gram120_run0_eq : (box18909_10_gram114_right.bind (run row18909Orientation.signs 2 0x43955491)) = box18909_10_gram120_run0 := by decide +kernel

private theorem box18909_10_gram120_run : box18909_10_gram114_right.bind (run row18909Orientation.signs 2 0x43955491) = box18909_10_gram120_run0 :=
  box18909_10_gram120_run0_eq

private def box18909_10_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram120_run0 0 0 3 9 (-43464262690110) false).map Grid.toRows)
private def box18909_10_gram120_left : Option (Grid 12) := box18909_10_gram120_leftRows.map Grid.ofRows
private theorem box18909_10_gram120_left_eq : splitChild? row18909Orientation.signs box18909_10_gram120_run0 0 0 3 9 (-43464262690110) false = box18909_10_gram120_left := by decide +kernel

private def box18909_10_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram120_run0 0 0 3 9 (-43464262690110) true).map Grid.toRows)
private def box18909_10_gram120_right : Option (Grid 12) := box18909_10_gram120_rightRows.map Grid.ofRows
private theorem box18909_10_gram120_right_eq : splitChild? row18909Orientation.signs box18909_10_gram120_run0 0 0 3 9 (-43464262690110) true = box18909_10_gram120_right := by decide +kernel

private def box18909_10_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram120_left.bind (run row18909Orientation.signs 2 0x43919031))).map Grid.toRows)
private def box18909_10_gram121_run0 : Option (Grid 12) := box18909_10_gram121_run0Rows.map Grid.ofRows
private theorem box18909_10_gram121_run0_eq : (box18909_10_gram120_left.bind (run row18909Orientation.signs 2 0x43919031)) = box18909_10_gram121_run0 := by decide +kernel

private theorem box18909_10_gram121_run : box18909_10_gram120_left.bind (run row18909Orientation.signs 2 0x43919031) = box18909_10_gram121_run0 :=
  box18909_10_gram121_run0_eq

private def box18909_10_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram121_run0 0 0 5 9 (47763369011857) false).map Grid.toRows)
private def box18909_10_gram121_left : Option (Grid 12) := box18909_10_gram121_leftRows.map Grid.ofRows
private theorem box18909_10_gram121_left_eq : splitChild? row18909Orientation.signs box18909_10_gram121_run0 0 0 5 9 (47763369011857) false = box18909_10_gram121_left := by decide +kernel

private def box18909_10_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram121_run0 0 0 5 9 (47763369011857) true).map Grid.toRows)
private def box18909_10_gram121_right : Option (Grid 12) := box18909_10_gram121_rightRows.map Grid.ofRows
private theorem box18909_10_gram121_right_eq : splitChild? row18909Orientation.signs box18909_10_gram121_run0 0 0 5 9 (47763369011857) true = box18909_10_gram121_right := by decide +kernel

private def box18909_10_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram121_left.bind (run row18909Orientation.signs 32 0x21966195916561946453925363526152653265916391213032102196619464936392615265326591639121303210619465936493619392532153639263902130321021536092925354915391))).map Grid.toRows)
private def box18909_10_gram122_run0 : Option (Grid 12) := box18909_10_gram122_run0Rows.map Grid.ofRows
private theorem box18909_10_gram122_run0_eq : (box18909_10_gram121_left.bind (run row18909Orientation.signs 32 0x21966195916561946453925363526152653265916391213032102196619464936392615265326591639121303210619465936493619392532153639263902130321021536092925354915391)) = box18909_10_gram122_run0 := by decide +kernel

private def box18909_10_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram122_run0.bind (run row18909Orientation.signs 6 0x219661959165619464539253))).map Grid.toRows)
private def box18909_10_gram122_run32 : Option (Grid 12) := box18909_10_gram122_run32Rows.map Grid.ofRows
private theorem box18909_10_gram122_run32_eq : (box18909_10_gram122_run0.bind (run row18909Orientation.signs 6 0x219661959165619464539253)) = box18909_10_gram122_run32 := by decide +kernel

private theorem box18909_10_gram122_run : box18909_10_gram121_left.bind (run row18909Orientation.signs 38 0x21966195916561946453925363526152653265916391213032102196619464936392615265326591639121303210619465936493619392532153639263902130321021536092925354915391) = box18909_10_gram122_run32 :=
  run_from_eq row18909Orientation.signs 32 6 0x21966195916561946453925363526152653265916391213032102196619464936392615265326591639121303210619465936493619392532153639263902130321021536092925354915391 box18909_10_gram122_run0_eq (box18909_10_gram122_run32_eq)

def box18909_10_gram122 : Tree 12 := .close 38 0x21966195916561946453925363526152653265916391213032102196619464936392615265326591639121303210619465936493619392532153639263902130321021536092925354915391
private theorem box18909_10_gram122_checked : box18909_10_gram122.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram121_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram122_run (by decide +kernel)

private def box18909_10_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram121_right.bind (run row18909Orientation.signs 8 0x61946593649363926390609292539051))).map Grid.toRows)
private def box18909_10_gram123_run0 : Option (Grid 12) := box18909_10_gram123_run0Rows.map Grid.ofRows
private theorem box18909_10_gram123_run0_eq : (box18909_10_gram121_right.bind (run row18909Orientation.signs 8 0x61946593649363926390609292539051)) = box18909_10_gram123_run0 := by decide +kernel

private theorem box18909_10_gram123_run : box18909_10_gram121_right.bind (run row18909Orientation.signs 8 0x61946593649363926390609292539051) = box18909_10_gram123_run0 :=
  box18909_10_gram123_run0_eq

private def box18909_10_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram123_run0 0 0 1 9 (69090869623711) false).map Grid.toRows)
private def box18909_10_gram123_left : Option (Grid 12) := box18909_10_gram123_leftRows.map Grid.ofRows
private theorem box18909_10_gram123_left_eq : splitChild? row18909Orientation.signs box18909_10_gram123_run0 0 0 1 9 (69090869623711) false = box18909_10_gram123_left := by decide +kernel

private def box18909_10_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram123_run0 0 0 1 9 (69090869623711) true).map Grid.toRows)
private def box18909_10_gram123_right : Option (Grid 12) := box18909_10_gram123_rightRows.map Grid.ofRows
private theorem box18909_10_gram123_right_eq : splitChild? row18909Orientation.signs box18909_10_gram123_run0 0 0 1 9 (69090869623711) true = box18909_10_gram123_right := by decide +kernel

private def box18909_10_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram123_left.bind (run row18909Orientation.signs 15 0x916261522130321021966594619464939253615265325491639153914391))).map Grid.toRows)
private def box18909_10_gram124_run0 : Option (Grid 12) := box18909_10_gram124_run0Rows.map Grid.ofRows
private theorem box18909_10_gram124_run0_eq : (box18909_10_gram123_left.bind (run row18909Orientation.signs 15 0x916261522130321021966594619464939253615265325491639153914391)) = box18909_10_gram124_run0 := by decide +kernel

private theorem box18909_10_gram124_run : box18909_10_gram123_left.bind (run row18909Orientation.signs 15 0x916261522130321021966594619464939253615265325491639153914391) = box18909_10_gram124_run0 :=
  box18909_10_gram124_run0_eq

def box18909_10_gram124 : Tree 12 := .close 15 0x916261522130321021966594619464939253615265325491639153914391
private theorem box18909_10_gram124_checked : box18909_10_gram124.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram123_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram124_run (by decide +kernel)

private def box18909_10_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram123_right.bind (run row18909Orientation.signs 9 0x312021966195619492536152653263915391))).map Grid.toRows)
private def box18909_10_gram125_run0 : Option (Grid 12) := box18909_10_gram125_run0Rows.map Grid.ofRows
private theorem box18909_10_gram125_run0_eq : (box18909_10_gram123_right.bind (run row18909Orientation.signs 9 0x312021966195619492536152653263915391)) = box18909_10_gram125_run0 := by decide +kernel

private theorem box18909_10_gram125_run : box18909_10_gram123_right.bind (run row18909Orientation.signs 9 0x312021966195619492536152653263915391) = box18909_10_gram125_run0 :=
  box18909_10_gram125_run0_eq

def box18909_10_gram125 : Tree 12 := .close 9 0x312021966195619492536152653263915391
private theorem box18909_10_gram125_checked : box18909_10_gram125.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram123_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram125_run (by decide +kernel)

def box18909_10_gram123 : Tree 12 := .split 8 0x61946593649363926390609292539051 1 9 (69090869623711) box18909_10_gram124 box18909_10_gram125
private theorem box18909_10_gram123_checked : box18909_10_gram123.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram121_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram123_run box18909_10_gram123_left_eq box18909_10_gram123_right_eq box18909_10_gram124_checked box18909_10_gram125_checked

def box18909_10_gram121 : Tree 12 := .split 2 0x43919031 5 9 (47763369011857) box18909_10_gram122 box18909_10_gram123
private theorem box18909_10_gram121_checked : box18909_10_gram121.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram120_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram121_run box18909_10_gram121_left_eq box18909_10_gram121_right_eq box18909_10_gram122_checked box18909_10_gram123_checked

private def box18909_10_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram120_right.bind (run row18909Orientation.signs 8 0x21302153639032102153539143919031))).map Grid.toRows)
private def box18909_10_gram126_run0 : Option (Grid 12) := box18909_10_gram126_run0Rows.map Grid.ofRows
private theorem box18909_10_gram126_run0_eq : (box18909_10_gram120_right.bind (run row18909Orientation.signs 8 0x21302153639032102153539143919031)) = box18909_10_gram126_run0 := by decide +kernel

private theorem box18909_10_gram126_run : box18909_10_gram120_right.bind (run row18909Orientation.signs 8 0x21302153639032102153539143919031) = box18909_10_gram126_run0 :=
  box18909_10_gram126_run0_eq

private def box18909_10_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram126_run0 0 0 5 9 (47763369011857) false).map Grid.toRows)
private def box18909_10_gram126_left : Option (Grid 12) := box18909_10_gram126_leftRows.map Grid.ofRows
private theorem box18909_10_gram126_left_eq : splitChild? row18909Orientation.signs box18909_10_gram126_run0 0 0 5 9 (47763369011857) false = box18909_10_gram126_left := by decide +kernel

private def box18909_10_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram126_run0 0 0 5 9 (47763369011857) true).map Grid.toRows)
private def box18909_10_gram126_right : Option (Grid 12) := box18909_10_gram126_rightRows.map Grid.ofRows
private theorem box18909_10_gram126_right_eq : splitChild? row18909Orientation.signs box18909_10_gram126_run0 0 0 5 9 (47763369011857) true = box18909_10_gram126_right := by decide +kernel

private def box18909_10_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram126_left.bind (run row18909Orientation.signs 31 0x7261763172316321213032102196639561956194649363526152653265916391213032102196619465936493729361939253639232109253215321303210))).map Grid.toRows)
private def box18909_10_gram127_run0 : Option (Grid 12) := box18909_10_gram127_run0Rows.map Grid.ofRows
private theorem box18909_10_gram127_run0_eq : (box18909_10_gram126_left.bind (run row18909Orientation.signs 31 0x7261763172316321213032102196639561956194649363526152653265916391213032102196619465936493729361939253639232109253215321303210)) = box18909_10_gram127_run0 := by decide +kernel

private theorem box18909_10_gram127_run : box18909_10_gram126_left.bind (run row18909Orientation.signs 31 0x7261763172316321213032102196639561956194649363526152653265916391213032102196619465936493729361939253639232109253215321303210) = box18909_10_gram127_run0 :=
  box18909_10_gram127_run0_eq

def box18909_10_gram127 : Tree 12 := .close 31 0x7261763172316321213032102196639561956194649363526152653265916391213032102196619465936493729361939253639232109253215321303210
private theorem box18909_10_gram127_checked : box18909_10_gram127.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram126_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram127_run (by decide +kernel)

private def box18909_10_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram126_right.bind (run row18909Orientation.signs 14 0x43212130321042962196619464936193925363923210925321535391))).map Grid.toRows)
private def box18909_10_gram128_run0 : Option (Grid 12) := box18909_10_gram128_run0Rows.map Grid.ofRows
private theorem box18909_10_gram128_run0_eq : (box18909_10_gram126_right.bind (run row18909Orientation.signs 14 0x43212130321042962196619464936193925363923210925321535391)) = box18909_10_gram128_run0 := by decide +kernel

private theorem box18909_10_gram128_run : box18909_10_gram126_right.bind (run row18909Orientation.signs 14 0x43212130321042962196619464936193925363923210925321535391) = box18909_10_gram128_run0 :=
  box18909_10_gram128_run0_eq

def box18909_10_gram128 : Tree 12 := .close 14 0x43212130321042962196619464936193925363923210925321535391
private theorem box18909_10_gram128_checked : box18909_10_gram128.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram126_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram128_run (by decide +kernel)

def box18909_10_gram126 : Tree 12 := .split 8 0x21302153639032102153539143919031 5 9 (47763369011857) box18909_10_gram127 box18909_10_gram128
private theorem box18909_10_gram126_checked : box18909_10_gram126.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram120_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram126_run box18909_10_gram126_left_eq box18909_10_gram126_right_eq box18909_10_gram127_checked box18909_10_gram128_checked

def box18909_10_gram120 : Tree 12 := .split 2 0x43955491 3 9 (-43464262690110) box18909_10_gram121 box18909_10_gram126
private theorem box18909_10_gram120_checked : box18909_10_gram120.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram114_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram120_run box18909_10_gram120_left_eq box18909_10_gram120_right_eq box18909_10_gram121_checked box18909_10_gram126_checked

def box18909_10_gram114 : Tree 12 := .split 0 0x0 1 9 (54195819370557) box18909_10_gram115 box18909_10_gram120
private theorem box18909_10_gram114_checked : box18909_10_gram114.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram94_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram114_run box18909_10_gram114_left_eq box18909_10_gram114_right_eq box18909_10_gram115_checked box18909_10_gram120_checked

def box18909_10_gram94 : Tree 12 := .split 0 0x0 5 9 (30519792312927) box18909_10_gram95 box18909_10_gram114
theorem box18909_10_gram94_checked : box18909_10_gram94.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram52_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram94_run box18909_10_gram94_left_eq box18909_10_gram94_right_eq box18909_10_gram95_checked box18909_10_gram114_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
