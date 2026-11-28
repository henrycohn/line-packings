module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30367 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30367_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30367Pattern row30367Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box30367_5_start : Option (Grid 12) := box30367_5_startRows.map Grid.ofRows
private theorem box30367_5_start_eq : (some (angleStart row30367Pattern row30367Cuts (205635062673177, 206004498580110))) = box30367_5_start := by decide +kernel

private def box30367_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_5_start.bind (run row30367Orientation.signs 17 0x65a274b975a995b7a643b481608181a5a1b585ba75a9ba97a386438663846084b361))).map Grid.toRows)
private def box30367_5_gram0_run0 : Option (Grid 12) := box30367_5_gram0_run0Rows.map Grid.ofRows
private theorem box30367_5_gram0_run0_eq : (box30367_5_start.bind (run row30367Orientation.signs 17 0x65a274b975a995b7a643b481608181a5a1b585ba75a9ba97a386438663846084b361)) = box30367_5_gram0_run0 := by decide +kernel

private theorem box30367_5_gram0_run : box30367_5_start.bind (run row30367Orientation.signs 17 0x65a274b975a995b7a643b481608181a5a1b585ba75a9ba97a386438663846084b361) = box30367_5_gram0_run0 :=
  box30367_5_gram0_run0_eq

private def box30367_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_5_gram0_run0 0 0 5 6 (113230990948676) false).map Grid.toRows)
private def box30367_5_gram0_left : Option (Grid 12) := box30367_5_gram0_leftRows.map Grid.ofRows
private theorem box30367_5_gram0_left_eq : splitChild? row30367Orientation.signs box30367_5_gram0_run0 0 0 5 6 (113230990948676) false = box30367_5_gram0_left := by decide +kernel

private def box30367_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_5_gram0_run0 0 0 5 6 (113230990948676) true).map Grid.toRows)
private def box30367_5_gram0_right : Option (Grid 12) := box30367_5_gram0_rightRows.map Grid.ofRows
private theorem box30367_5_gram0_right_eq : splitChild? row30367Orientation.signs box30367_5_gram0_run0 0 0 5 6 (113230990948676) true = box30367_5_gram0_right := by decide +kernel

private def box30367_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_5_gram0_left.bind (run row30367Orientation.signs 28 0xa3423286321031843160312096a7318621808160324050863284a6826082824054b140818160b49774a260824082821021ba82b572b5b265))).map Grid.toRows)
private def box30367_5_gram1_run0 : Option (Grid 12) := box30367_5_gram1_run0Rows.map Grid.ofRows
private theorem box30367_5_gram1_run0_eq : (box30367_5_gram0_left.bind (run row30367Orientation.signs 28 0xa3423286321031843160312096a7318621808160324050863284a6826082824054b140818160b49774a260824082821021ba82b572b5b265)) = box30367_5_gram1_run0 := by decide +kernel

private theorem box30367_5_gram1_run : box30367_5_gram0_left.bind (run row30367Orientation.signs 28 0xa3423286321031843160312096a7318621808160324050863284a6826082824054b140818160b49774a260824082821021ba82b572b5b265) = box30367_5_gram1_run0 :=
  box30367_5_gram1_run0_eq

private def box30367_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_5_gram1_run0 0 0 4 5 (112285406150426) false).map Grid.toRows)
private def box30367_5_gram1_left : Option (Grid 12) := box30367_5_gram1_leftRows.map Grid.ofRows
private theorem box30367_5_gram1_left_eq : splitChild? row30367Orientation.signs box30367_5_gram1_run0 0 0 4 5 (112285406150426) false = box30367_5_gram1_left := by decide +kernel

private def box30367_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_5_gram1_run0 0 0 4 5 (112285406150426) true).map Grid.toRows)
private def box30367_5_gram1_right : Option (Grid 12) := box30367_5_gram1_rightRows.map Grid.ofRows
private theorem box30367_5_gram1_right_eq : splitChild? row30367Orientation.signs box30367_5_gram1_run0 0 0 4 5 (112285406150426) true = box30367_5_gram1_right := by decide +kernel

private def box30367_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_5_gram1_left.bind (run row30367Orientation.signs 3 0x53b8b384a154))).map Grid.toRows)
private def box30367_5_gram2_run0 : Option (Grid 12) := box30367_5_gram2_run0Rows.map Grid.ofRows
private theorem box30367_5_gram2_run0_eq : (box30367_5_gram1_left.bind (run row30367Orientation.signs 3 0x53b8b384a154)) = box30367_5_gram2_run0 := by decide +kernel

private theorem box30367_5_gram2_run : box30367_5_gram1_left.bind (run row30367Orientation.signs 3 0x53b8b384a154) = box30367_5_gram2_run0 :=
  box30367_5_gram2_run0_eq

private def box30367_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_5_gram2_run0 0 0 5 6 (68369535170997) false).map Grid.toRows)
private def box30367_5_gram2_left : Option (Grid 12) := box30367_5_gram2_leftRows.map Grid.ofRows
private theorem box30367_5_gram2_left_eq : splitChild? row30367Orientation.signs box30367_5_gram2_run0 0 0 5 6 (68369535170997) false = box30367_5_gram2_left := by decide +kernel

private def box30367_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_5_gram2_run0 0 0 5 6 (68369535170997) true).map Grid.toRows)
private def box30367_5_gram2_right : Option (Grid 12) := box30367_5_gram2_rightRows.map Grid.ofRows
private theorem box30367_5_gram2_right_eq : splitChild? row30367Orientation.signs box30367_5_gram2_run0 0 0 5 6 (68369535170997) true = box30367_5_gram2_right := by decide +kernel

private def box30367_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_5_gram2_left.bind (run row30367Orientation.signs 20 0x8065506440b365b26082b052b381408181b03160821054862186b2658165b0655062b05260525061))).map Grid.toRows)
private def box30367_5_gram3_run0 : Option (Grid 12) := box30367_5_gram3_run0Rows.map Grid.ofRows
private theorem box30367_5_gram3_run0_eq : (box30367_5_gram2_left.bind (run row30367Orientation.signs 20 0x8065506440b365b26082b052b381408181b03160821054862186b2658165b0655062b05260525061)) = box30367_5_gram3_run0 := by decide +kernel

private theorem box30367_5_gram3_run : box30367_5_gram2_left.bind (run row30367Orientation.signs 20 0x8065506440b365b26082b052b381408181b03160821054862186b2658165b0655062b05260525061) = box30367_5_gram3_run0 :=
  box30367_5_gram3_run0_eq

def box30367_5_gram3 : Tree 12 := .close 20 0x8065506440b365b26082b052b381408181b03160821054862186b2658165b0655062b05260525061
private theorem box30367_5_gram3_checked : box30367_5_gram3.checkToFrom row30367Orientation.signs (fun _ => false) box30367_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box30367_5_gram3_run (by decide +kernel)

private def box30367_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_5_gram2_right.bind (run row30367Orientation.signs 32 0x85baba9782b581a56084975360825362408181608240324085baba9740866084975360825362824032404081816053863286408682b581a585baba97975360825362824032406081408181605386328682b581a56082408285baba9782b5975385baba975386975353a8a3755362))).map Grid.toRows)
private def box30367_5_gram4_run0 : Option (Grid 12) := box30367_5_gram4_run0Rows.map Grid.ofRows
private theorem box30367_5_gram4_run0_eq : (box30367_5_gram2_right.bind (run row30367Orientation.signs 32 0x85baba9782b581a56084975360825362408181608240324085baba9740866084975360825362824032404081816053863286408682b581a585baba97975360825362824032406081408181605386328682b581a56082408285baba9782b5975385baba975386975353a8a3755362)) = box30367_5_gram4_run0 := by decide +kernel

private def box30367_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_5_gram4_run0.bind (run row30367Orientation.signs 23 0x85baba9782b581a56084975360825362408181608240324085baba97408660849753608253628240324040818160))).map Grid.toRows)
private def box30367_5_gram4_run32 : Option (Grid 12) := box30367_5_gram4_run32Rows.map Grid.ofRows
private theorem box30367_5_gram4_run32_eq : (box30367_5_gram4_run0.bind (run row30367Orientation.signs 23 0x85baba9782b581a56084975360825362408181608240324085baba97408660849753608253628240324040818160)) = box30367_5_gram4_run32 := by decide +kernel

private theorem box30367_5_gram4_run : box30367_5_gram2_right.bind (run row30367Orientation.signs 55 0x85baba9782b581a56084975360825362408181608240324085baba9740866084975360825362824032404081816053863286408682b581a585baba97975360825362824032406081408181605386328682b581a56082408285baba9782b5975385baba975386975353a8a3755362) = box30367_5_gram4_run32 :=
  run_from_eq row30367Orientation.signs 32 23 0x85baba9782b581a56084975360825362408181608240324085baba9740866084975360825362824032404081816053863286408682b581a585baba97975360825362824032406081408181605386328682b581a56082408285baba9782b5975385baba975386975353a8a3755362 box30367_5_gram4_run0_eq (box30367_5_gram4_run32_eq)

private def box30367_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_5_gram4_run32 0 0 4 5 (67896742771872) false).map Grid.toRows)
private def box30367_5_gram4_left : Option (Grid 12) := box30367_5_gram4_leftRows.map Grid.ofRows
private theorem box30367_5_gram4_left_eq : splitChild? row30367Orientation.signs box30367_5_gram4_run32 0 0 4 5 (67896742771872) false = box30367_5_gram4_left := by decide +kernel

private def box30367_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_5_gram4_run32 0 0 4 5 (67896742771872) true).map Grid.toRows)
private def box30367_5_gram4_right : Option (Grid 12) := box30367_5_gram4_rightRows.map Grid.ofRows
private theorem box30367_5_gram4_right_eq : splitChild? row30367Orientation.signs box30367_5_gram4_run32 0 0 4 5 (67896742771872) true = box30367_5_gram4_right := by decide +kernel

private def box30367_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_5_gram4_left.bind (run row30367Orientation.signs 29 0xb0a3b08380a2a382a082b381a0513160b3403240812081a54395b3755384318421848254a15460546082b05240525042b4814081504181608240))).map Grid.toRows)
private def box30367_5_gram5_run0 : Option (Grid 12) := box30367_5_gram5_run0Rows.map Grid.ofRows
private theorem box30367_5_gram5_run0_eq : (box30367_5_gram4_left.bind (run row30367Orientation.signs 29 0xb0a3b08380a2a382a082b381a0513160b3403240812081a54395b3755384318421848254a15460546082b05240525042b4814081504181608240)) = box30367_5_gram5_run0 := by decide +kernel

private theorem box30367_5_gram5_run : box30367_5_gram4_left.bind (run row30367Orientation.signs 29 0xb0a3b08380a2a382a082b381a0513160b3403240812081a54395b3755384318421848254a15460546082b05240525042b4814081504181608240) = box30367_5_gram5_run0 :=
  box30367_5_gram5_run0_eq

def box30367_5_gram5 : Tree 12 := .close 29 0xb0a3b08380a2a382a082b381a0513160b3403240812081a54395b3755384318421848254a15460546082b05240525042b4814081504181608240
private theorem box30367_5_gram5_checked : box30367_5_gram5.checkToFrom row30367Orientation.signs (fun _ => false) box30367_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box30367_5_gram5_run (by decide +kernel)

private def box30367_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_5_gram4_right.bind (run row30367Orientation.signs 7 0x2186729592b69865746596549254))).map Grid.toRows)
private def box30367_5_gram6_run0 : Option (Grid 12) := box30367_5_gram6_run0Rows.map Grid.ofRows
private theorem box30367_5_gram6_run0_eq : (box30367_5_gram4_right.bind (run row30367Orientation.signs 7 0x2186729592b69865746596549254)) = box30367_5_gram6_run0 := by decide +kernel

private theorem box30367_5_gram6_run : box30367_5_gram4_right.bind (run row30367Orientation.signs 7 0x2186729592b69865746596549254) = box30367_5_gram6_run0 :=
  box30367_5_gram6_run0_eq

private def box30367_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_5_gram6_run0 0 0 5 6 (90800263059836) false).map Grid.toRows)
private def box30367_5_gram6_left : Option (Grid 12) := box30367_5_gram6_leftRows.map Grid.ofRows
private theorem box30367_5_gram6_left_eq : splitChild? row30367Orientation.signs box30367_5_gram6_run0 0 0 5 6 (90800263059836) false = box30367_5_gram6_left := by decide +kernel

private def box30367_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_5_gram6_run0 0 0 5 6 (90800263059836) true).map Grid.toRows)
private def box30367_5_gram6_right : Option (Grid 12) := box30367_5_gram6_rightRows.map Grid.ofRows
private theorem box30367_5_gram6_right_eq : splitChild? row30367Orientation.signs box30367_5_gram6_run0 0 0 5 6 (90800263059836) true = box30367_5_gram6_right := by decide +kernel

private def box30367_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_5_gram6_left.bind (run row30367Orientation.signs 32 0x84324381843143b0b460316081a531a5a3756375618460848593b043b3a2a38260825362b052b481b3814081b3615061316032408120821053865086427663759865b26572652165318461522180))).map Grid.toRows)
private def box30367_5_gram7_run0 : Option (Grid 12) := box30367_5_gram7_run0Rows.map Grid.ofRows
private theorem box30367_5_gram7_run0_eq : (box30367_5_gram6_left.bind (run row30367Orientation.signs 32 0x84324381843143b0b460316081a531a5a3756375618460848593b043b3a2a38260825362b052b481b3814081b3615061316032408120821053865086427663759865b26572652165318461522180)) = box30367_5_gram7_run0 := by decide +kernel

private def box30367_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_5_gram7_run0.bind (run row30367Orientation.signs 7 0x84324381843143b0b460316081a5))).map Grid.toRows)
private def box30367_5_gram7_run32 : Option (Grid 12) := box30367_5_gram7_run32Rows.map Grid.ofRows
private theorem box30367_5_gram7_run32_eq : (box30367_5_gram7_run0.bind (run row30367Orientation.signs 7 0x84324381843143b0b460316081a5)) = box30367_5_gram7_run32 := by decide +kernel

private theorem box30367_5_gram7_run : box30367_5_gram6_left.bind (run row30367Orientation.signs 39 0x84324381843143b0b460316081a531a5a3756375618460848593b043b3a2a38260825362b052b481b3814081b3615061316032408120821053865086427663759865b26572652165318461522180) = box30367_5_gram7_run32 :=
  run_from_eq row30367Orientation.signs 32 7 0x84324381843143b0b460316081a531a5a3756375618460848593b043b3a2a38260825362b052b481b3814081b3615061316032408120821053865086427663759865b26572652165318461522180 box30367_5_gram7_run0_eq (box30367_5_gram7_run32_eq)

def box30367_5_gram7 : Tree 12 := .close 39 0x84324381843143b0b460316081a531a5a3756375618460848593b043b3a2a38260825362b052b481b3814081b3615061316032408120821053865086427663759865b26572652165318461522180
private theorem box30367_5_gram7_checked : box30367_5_gram7.checkToFrom row30367Orientation.signs (fun _ => false) box30367_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box30367_5_gram7_run (by decide +kernel)

private def box30367_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_5_gram6_right.bind (run row30367Orientation.signs 11 0x432032a8427682b57295a3757465b265926585935362))).map Grid.toRows)
private def box30367_5_gram8_run0 : Option (Grid 12) := box30367_5_gram8_run0Rows.map Grid.ofRows
private theorem box30367_5_gram8_run0_eq : (box30367_5_gram6_right.bind (run row30367Orientation.signs 11 0x432032a8427682b57295a3757465b265926585935362)) = box30367_5_gram8_run0 := by decide +kernel

private theorem box30367_5_gram8_run : box30367_5_gram6_right.bind (run row30367Orientation.signs 11 0x432032a8427682b57295a3757465b265926585935362) = box30367_5_gram8_run0 :=
  box30367_5_gram8_run0_eq

def box30367_5_gram8 : Tree 12 := .close 11 0x432032a8427682b57295a3757465b265926585935362
private theorem box30367_5_gram8_checked : box30367_5_gram8.checkToFrom row30367Orientation.signs (fun _ => false) box30367_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box30367_5_gram8_run (by decide +kernel)

def box30367_5_gram6 : Tree 12 := .split 7 0x2186729592b69865746596549254 5 6 (90800263059836) box30367_5_gram7 box30367_5_gram8
private theorem box30367_5_gram6_checked : box30367_5_gram6.checkToFrom row30367Orientation.signs (fun _ => false) box30367_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box30367_5_gram6_run box30367_5_gram6_left_eq box30367_5_gram6_right_eq box30367_5_gram7_checked box30367_5_gram8_checked

def box30367_5_gram4 : Tree 12 := .split 55 0x85baba9782b581a56084975360825362408181608240324085baba9740866084975360825362824032404081816053863286408682b581a585baba97975360825362824032406081408181605386328682b581a56082408285baba9782b5975385baba975386975353a8a3755362 4 5 (67896742771872) box30367_5_gram5 box30367_5_gram6
private theorem box30367_5_gram4_checked : box30367_5_gram4.checkToFrom row30367Orientation.signs (fun _ => false) box30367_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box30367_5_gram4_run box30367_5_gram4_left_eq box30367_5_gram4_right_eq box30367_5_gram5_checked box30367_5_gram6_checked

def box30367_5_gram2 : Tree 12 := .split 3 0x53b8b384a154 5 6 (68369535170997) box30367_5_gram3 box30367_5_gram4
private theorem box30367_5_gram2_checked : box30367_5_gram2.checkToFrom row30367Orientation.signs (fun _ => false) box30367_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box30367_5_gram2_run box30367_5_gram2_left_eq box30367_5_gram2_right_eq box30367_5_gram3_checked box30367_5_gram4_checked

private def box30367_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_5_gram1_right.bind (run row30367Orientation.signs 21 0x9853983253418240324031b853a832a892b682b5b395a375986596549254654353425432405185415341))).map Grid.toRows)
private def box30367_5_gram9_run0 : Option (Grid 12) := box30367_5_gram9_run0Rows.map Grid.ofRows
private theorem box30367_5_gram9_run0_eq : (box30367_5_gram1_right.bind (run row30367Orientation.signs 21 0x9853983253418240324031b853a832a892b682b5b395a375986596549254654353425432405185415341)) = box30367_5_gram9_run0 := by decide +kernel

private theorem box30367_5_gram9_run : box30367_5_gram1_right.bind (run row30367Orientation.signs 21 0x9853983253418240324031b853a832a892b682b5b395a375986596549254654353425432405185415341) = box30367_5_gram9_run0 :=
  box30367_5_gram9_run0_eq

def box30367_5_gram9 : Tree 12 := .close 21 0x9853983253418240324031b853a832a892b682b5b395a375986596549254654353425432405185415341
private theorem box30367_5_gram9_checked : box30367_5_gram9.checkToFrom row30367Orientation.signs (fun _ => false) box30367_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box30367_5_gram9_run (by decide +kernel)

def box30367_5_gram1 : Tree 12 := .split 28 0xa3423286321031843160312096a7318621808160324050863284a6826082824054b140818160b49774a260824082821021ba82b572b5b265 4 5 (112285406150426) box30367_5_gram2 box30367_5_gram9
private theorem box30367_5_gram1_checked : box30367_5_gram1.checkToFrom row30367Orientation.signs (fun _ => false) box30367_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30367_5_gram1_run box30367_5_gram1_left_eq box30367_5_gram1_right_eq box30367_5_gram2_checked box30367_5_gram9_checked

private def box30367_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_5_gram0_right.bind (run row30367Orientation.signs 31 0xb385b37553847583548385735463536287b1b3816571b3713240321053b8b17571a4b3843184408132608160316021ba31b7b49740867465716560525061))).map Grid.toRows)
private def box30367_5_gram10_run0 : Option (Grid 12) := box30367_5_gram10_run0Rows.map Grid.ofRows
private theorem box30367_5_gram10_run0_eq : (box30367_5_gram0_right.bind (run row30367Orientation.signs 31 0xb385b37553847583548385735463536287b1b3816571b3713240321053b8b17571a4b3843184408132608160316021ba31b7b49740867465716560525061)) = box30367_5_gram10_run0 := by decide +kernel

private theorem box30367_5_gram10_run : box30367_5_gram0_right.bind (run row30367Orientation.signs 31 0xb385b37553847583548385735463536287b1b3816571b3713240321053b8b17571a4b3843184408132608160316021ba31b7b49740867465716560525061) = box30367_5_gram10_run0 :=
  box30367_5_gram10_run0_eq

def box30367_5_gram10 : Tree 12 := .close 31 0xb385b37553847583548385735463536287b1b3816571b3713240321053b8b17571a4b3843184408132608160316021ba31b7b49740867465716560525061
private theorem box30367_5_gram10_checked : box30367_5_gram10.checkToFrom row30367Orientation.signs (fun _ => false) box30367_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box30367_5_gram10_run (by decide +kernel)

def box30367_5_gram0 : Tree 12 := .split 17 0x65a274b975a995b7a643b481608181a5a1b585ba75a9ba97a386438663846084b361 5 6 (113230990948676) box30367_5_gram1 box30367_5_gram10
private theorem box30367_5_gram0_checked : box30367_5_gram0.checkToFrom row30367Orientation.signs (fun _ => false) box30367_5_start = true :=
  Tree.checkToFrom_split_eq box30367_5_gram0_run box30367_5_gram0_left_eq box30367_5_gram0_right_eq box30367_5_gram1_checked box30367_5_gram10_checked

def box30367_5 : CoherenceTree 12 := .box box30367_5_gram0

theorem box30367_5_checked : box30367_5.withAngles row30367Pattern row30367Orientation.signs row30367Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30367Pattern) (s := row30367Orientation.signs) (cuts := row30367Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30367_5_gram0)
    box30367_5_start_eq box30367_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
