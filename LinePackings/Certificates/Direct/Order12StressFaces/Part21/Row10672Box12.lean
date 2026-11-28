module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10672 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10672_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10672Pattern row10672Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box10672_12_start : Option (Grid 12) := box10672_12_startRows.map Grid.ofRows
private theorem box10672_12_start_eq : (some (angleStart row10672Pattern row10672Cuts (208221114021707, 208590549928640))) = box10672_12_start := by decide +kernel

private def box10672_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_start.bind (run row10672Orientation.signs 9 0x32102130321064a543919041403121303210))).map Grid.toRows)
private def box10672_12_gram0_run0 : Option (Grid 12) := box10672_12_gram0_run0Rows.map Grid.ofRows
private theorem box10672_12_gram0_run0_eq : (box10672_12_start.bind (run row10672Orientation.signs 9 0x32102130321064a543919041403121303210)) = box10672_12_gram0_run0 := by decide +kernel

private theorem box10672_12_gram0_run : box10672_12_start.bind (run row10672Orientation.signs 9 0x32102130321064a543919041403121303210) = box10672_12_gram0_run0 :=
  box10672_12_gram0_run0_eq

private def box10672_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram0_run0 0 0 1 10 (119621583717204) false).map Grid.toRows)
private def box10672_12_gram0_left : Option (Grid 12) := box10672_12_gram0_leftRows.map Grid.ofRows
private theorem box10672_12_gram0_left_eq : splitChild? row10672Orientation.signs box10672_12_gram0_run0 0 0 1 10 (119621583717204) false = box10672_12_gram0_left := by decide +kernel

private def box10672_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram0_run0 0 0 1 10 (119621583717204) true).map Grid.toRows)
private def box10672_12_gram0_right : Option (Grid 12) := box10672_12_gram0_rightRows.map Grid.ofRows
private theorem box10672_12_gram0_right_eq : splitChild? row10672Orientation.signs box10672_12_gram0_run0 0 0 1 10 (119621583717204) true = box10672_12_gram0_right := by decide +kernel

private def box10672_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram0_left.bind (run row10672Orientation.signs 5 0x81434310403143104031))).map Grid.toRows)
private def box10672_12_gram1_run0 : Option (Grid 12) := box10672_12_gram1_run0Rows.map Grid.ofRows
private theorem box10672_12_gram1_run0_eq : (box10672_12_gram0_left.bind (run row10672Orientation.signs 5 0x81434310403143104031)) = box10672_12_gram1_run0 := by decide +kernel

private theorem box10672_12_gram1_run : box10672_12_gram0_left.bind (run row10672Orientation.signs 5 0x81434310403143104031) = box10672_12_gram1_run0 :=
  box10672_12_gram1_run0_eq

private def box10672_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram1_run0 0 0 1 8 (152950697276398) false).map Grid.toRows)
private def box10672_12_gram1_left : Option (Grid 12) := box10672_12_gram1_leftRows.map Grid.ofRows
private theorem box10672_12_gram1_left_eq : splitChild? row10672Orientation.signs box10672_12_gram1_run0 0 0 1 8 (152950697276398) false = box10672_12_gram1_left := by decide +kernel

private def box10672_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram1_run0 0 0 1 8 (152950697276398) true).map Grid.toRows)
private def box10672_12_gram1_right : Option (Grid 12) := box10672_12_gram1_rightRows.map Grid.ofRows
private theorem box10672_12_gram1_right_eq : splitChild? row10672Orientation.signs box10672_12_gram1_run0 0 0 1 8 (152950697276398) true = box10672_12_gram1_right := by decide +kernel

private def box10672_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_12_gram2_run0 : Option (Grid 12) := box10672_12_gram2_run0Rows.map Grid.ofRows
private theorem box10672_12_gram2_run0_eq : (box10672_12_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_12_gram2_run0 := by decide +kernel

private theorem box10672_12_gram2_run : box10672_12_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_12_gram2_run0 :=
  box10672_12_gram2_run0_eq

def box10672_12_gram2 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_12_gram2_checked : box10672_12_gram2.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box10672_12_gram2_run (by decide +kernel)

private def box10672_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram1_right.bind (run row10672Orientation.signs 2 0x43919184))).map Grid.toRows)
private def box10672_12_gram3_run0 : Option (Grid 12) := box10672_12_gram3_run0Rows.map Grid.ofRows
private theorem box10672_12_gram3_run0_eq : (box10672_12_gram1_right.bind (run row10672Orientation.signs 2 0x43919184)) = box10672_12_gram3_run0 := by decide +kernel

private theorem box10672_12_gram3_run : box10672_12_gram1_right.bind (run row10672Orientation.signs 2 0x43919184) = box10672_12_gram3_run0 :=
  box10672_12_gram3_run0_eq

private def box10672_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram3_run0 0 0 1 10 (75137100611486) false).map Grid.toRows)
private def box10672_12_gram3_left : Option (Grid 12) := box10672_12_gram3_leftRows.map Grid.ofRows
private theorem box10672_12_gram3_left_eq : splitChild? row10672Orientation.signs box10672_12_gram3_run0 0 0 1 10 (75137100611486) false = box10672_12_gram3_left := by decide +kernel

private def box10672_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram3_run0 0 0 1 10 (75137100611486) true).map Grid.toRows)
private def box10672_12_gram3_right : Option (Grid 12) := box10672_12_gram3_rightRows.map Grid.ofRows
private theorem box10672_12_gram3_right_eq : splitChild? row10672Orientation.signs box10672_12_gram3_run0 0 0 1 10 (75137100611486) true = box10672_12_gram3_right := by decide +kernel

private def box10672_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram3_left.bind (run row10672Orientation.signs 6 0x4310a04140314310a3414031))).map Grid.toRows)
private def box10672_12_gram4_run0 : Option (Grid 12) := box10672_12_gram4_run0Rows.map Grid.ofRows
private theorem box10672_12_gram4_run0_eq : (box10672_12_gram3_left.bind (run row10672Orientation.signs 6 0x4310a04140314310a3414031)) = box10672_12_gram4_run0 := by decide +kernel

private theorem box10672_12_gram4_run : box10672_12_gram3_left.bind (run row10672Orientation.signs 6 0x4310a04140314310a3414031) = box10672_12_gram4_run0 :=
  box10672_12_gram4_run0_eq

private def box10672_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram4_run0 0 0 1 8 (180770623602519) false).map Grid.toRows)
private def box10672_12_gram4_left : Option (Grid 12) := box10672_12_gram4_leftRows.map Grid.ofRows
private theorem box10672_12_gram4_left_eq : splitChild? row10672Orientation.signs box10672_12_gram4_run0 0 0 1 8 (180770623602519) false = box10672_12_gram4_left := by decide +kernel

private def box10672_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram4_run0 0 0 1 8 (180770623602519) true).map Grid.toRows)
private def box10672_12_gram4_right : Option (Grid 12) := box10672_12_gram4_rightRows.map Grid.ofRows
private theorem box10672_12_gram4_right_eq : splitChild? row10672Orientation.signs box10672_12_gram4_run0 0 0 1 8 (180770623602519) true = box10672_12_gram4_right := by decide +kernel

private def box10672_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram4_left.bind (run row10672Orientation.signs 32 0x43104098809490629231403132a02130431060a8a894a394a094809493849084906292a1a971403132a0431060a8a3947193a7914031431086949384719360a2a0814031431064a9a89493844391a9414031918443818031))).map Grid.toRows)
private def box10672_12_gram5_run0 : Option (Grid 12) := box10672_12_gram5_run0Rows.map Grid.ofRows
private theorem box10672_12_gram5_run0_eq : (box10672_12_gram4_left.bind (run row10672Orientation.signs 32 0x43104098809490629231403132a02130431060a8a894a394a094809493849084906292a1a971403132a0431060a8a3947193a7914031431086949384719360a2a0814031431064a9a89493844391a9414031918443818031)) = box10672_12_gram5_run0 := by decide +kernel

private def box10672_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram5_run0.bind (run row10672Orientation.signs 12 0x43104098809490629231403132a02130431060a8a894a394))).map Grid.toRows)
private def box10672_12_gram5_run32 : Option (Grid 12) := box10672_12_gram5_run32Rows.map Grid.ofRows
private theorem box10672_12_gram5_run32_eq : (box10672_12_gram5_run0.bind (run row10672Orientation.signs 12 0x43104098809490629231403132a02130431060a8a894a394)) = box10672_12_gram5_run32 := by decide +kernel

private theorem box10672_12_gram5_run : box10672_12_gram4_left.bind (run row10672Orientation.signs 44 0x43104098809490629231403132a02130431060a8a894a394a094809493849084906292a1a971403132a0431060a8a3947193a7914031431086949384719360a2a0814031431064a9a89493844391a9414031918443818031) = box10672_12_gram5_run32 :=
  run_from_eq row10672Orientation.signs 32 12 0x43104098809490629231403132a02130431060a8a894a394a094809493849084906292a1a971403132a0431060a8a3947193a7914031431086949384719360a2a0814031431064a9a89493844391a9414031918443818031 box10672_12_gram5_run0_eq (box10672_12_gram5_run32_eq)

def box10672_12_gram5 : Tree 12 := .close 44 0x43104098809490629231403132a02130431060a8a894a394a094809493849084906292a1a971403132a0431060a8a3947193a7914031431086949384719360a2a0814031431064a9a89493844391a9414031918443818031
private theorem box10672_12_gram5_checked : box10672_12_gram5.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box10672_12_gram5_run (by decide +kernel)

private def box10672_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram4_right.bind (run row10672Orientation.signs 7 0x4031a79143919031918443818031))).map Grid.toRows)
private def box10672_12_gram6_run0 : Option (Grid 12) := box10672_12_gram6_run0Rows.map Grid.ofRows
private theorem box10672_12_gram6_run0_eq : (box10672_12_gram4_right.bind (run row10672Orientation.signs 7 0x4031a79143919031918443818031)) = box10672_12_gram6_run0 := by decide +kernel

private theorem box10672_12_gram6_run : box10672_12_gram4_right.bind (run row10672Orientation.signs 7 0x4031a79143919031918443818031) = box10672_12_gram6_run0 :=
  box10672_12_gram6_run0_eq

private def box10672_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram6_run0 0 0 1 10 (52894859058627) false).map Grid.toRows)
private def box10672_12_gram6_left : Option (Grid 12) := box10672_12_gram6_leftRows.map Grid.ofRows
private theorem box10672_12_gram6_left_eq : splitChild? row10672Orientation.signs box10672_12_gram6_run0 0 0 1 10 (52894859058627) false = box10672_12_gram6_left := by decide +kernel

private def box10672_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram6_run0 0 0 1 10 (52894859058627) true).map Grid.toRows)
private def box10672_12_gram6_right : Option (Grid 12) := box10672_12_gram6_rightRows.map Grid.ofRows
private theorem box10672_12_gram6_right_eq : splitChild? row10672Orientation.signs box10672_12_gram6_run0 0 0 1 10 (52894859058627) true = box10672_12_gram6_right := by decide +kernel

private def box10672_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram6_left.bind (run row10672Orientation.signs 7 0x3120217661a9619761a472a1a971))).map Grid.toRows)
private def box10672_12_gram7_run0 : Option (Grid 12) := box10672_12_gram7_run0Rows.map Grid.ofRows
private theorem box10672_12_gram7_run0_eq : (box10672_12_gram6_left.bind (run row10672Orientation.signs 7 0x3120217661a9619761a472a1a971)) = box10672_12_gram7_run0 := by decide +kernel

private theorem box10672_12_gram7_run : box10672_12_gram6_left.bind (run row10672Orientation.signs 7 0x3120217661a9619761a472a1a971) = box10672_12_gram7_run0 :=
  box10672_12_gram7_run0_eq

def box10672_12_gram7 : Tree 12 := .close 7 0x3120217661a9619761a472a1a971
private theorem box10672_12_gram7_checked : box10672_12_gram7.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box10672_12_gram7_run (by decide +kernel)

private def box10672_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram6_right.bind (run row10672Orientation.signs 31 0x9062923132a021a0a38060a8a096a094906292a160a8a081a971867161a76197a894719387a1a791a97161a997a6a29661a4a89492a1a791a971a941a041))).map Grid.toRows)
private def box10672_12_gram8_run0 : Option (Grid 12) := box10672_12_gram8_run0Rows.map Grid.ofRows
private theorem box10672_12_gram8_run0_eq : (box10672_12_gram6_right.bind (run row10672Orientation.signs 31 0x9062923132a021a0a38060a8a096a094906292a160a8a081a971867161a76197a894719387a1a791a97161a997a6a29661a4a89492a1a791a971a941a041)) = box10672_12_gram8_run0 := by decide +kernel

private theorem box10672_12_gram8_run : box10672_12_gram6_right.bind (run row10672Orientation.signs 31 0x9062923132a021a0a38060a8a096a094906292a160a8a081a971867161a76197a894719387a1a791a97161a997a6a29661a4a89492a1a791a971a941a041) = box10672_12_gram8_run0 :=
  box10672_12_gram8_run0_eq

def box10672_12_gram8 : Tree 12 := .close 31 0x9062923132a021a0a38060a8a096a094906292a160a8a081a971867161a76197a894719387a1a791a97161a997a6a29661a4a89492a1a791a971a941a041
private theorem box10672_12_gram8_checked : box10672_12_gram8.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box10672_12_gram8_run (by decide +kernel)

def box10672_12_gram6 : Tree 12 := .split 7 0x4031a79143919031918443818031 1 10 (52894859058627) box10672_12_gram7 box10672_12_gram8
private theorem box10672_12_gram6_checked : box10672_12_gram6.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box10672_12_gram6_run box10672_12_gram6_left_eq box10672_12_gram6_right_eq box10672_12_gram7_checked box10672_12_gram8_checked

def box10672_12_gram4 : Tree 12 := .split 6 0x4310a04140314310a3414031 1 8 (180770623602519) box10672_12_gram5 box10672_12_gram6
private theorem box10672_12_gram4_checked : box10672_12_gram4.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box10672_12_gram4_run box10672_12_gram4_left_eq box10672_12_gram4_right_eq box10672_12_gram5_checked box10672_12_gram6_checked

private def box10672_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram3_right.bind (run row10672Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10672_12_gram9_run0 : Option (Grid 12) := box10672_12_gram9_run0Rows.map Grid.ofRows
private theorem box10672_12_gram9_run0_eq : (box10672_12_gram3_right.bind (run row10672Orientation.signs 1 0xa041)) = box10672_12_gram9_run0 := by decide +kernel

private theorem box10672_12_gram9_run : box10672_12_gram3_right.bind (run row10672Orientation.signs 1 0xa041) = box10672_12_gram9_run0 :=
  box10672_12_gram9_run0_eq

private def box10672_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram9_run0 0 0 1 8 (180770623602519) false).map Grid.toRows)
private def box10672_12_gram9_left : Option (Grid 12) := box10672_12_gram9_leftRows.map Grid.ofRows
private theorem box10672_12_gram9_left_eq : splitChild? row10672Orientation.signs box10672_12_gram9_run0 0 0 1 8 (180770623602519) false = box10672_12_gram9_left := by decide +kernel

private def box10672_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram9_run0 0 0 1 8 (180770623602519) true).map Grid.toRows)
private def box10672_12_gram9_right : Option (Grid 12) := box10672_12_gram9_rightRows.map Grid.ofRows
private theorem box10672_12_gram9_right_eq : splitChild? row10672Orientation.signs box10672_12_gram9_run0 0 0 1 8 (180770623602519) true = box10672_12_gram9_right := by decide +kernel

private def box10672_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram9_left.bind (run row10672Orientation.signs 32 0x4310409880949062923132a0214060a8a0968694a0949062a391a97192319031403142a032a060a86498a794869493847193a391a97164986497a79486947493214043106498649786949384749371937491a971403142a04310649864978694938474937193403143106497938474934031431093844031743043107093a34190314031431074914391403191844381a0818031))).map Grid.toRows)
private def box10672_12_gram10_run0 : Option (Grid 12) := box10672_12_gram10_run0Rows.map Grid.ofRows
private theorem box10672_12_gram10_run0_eq : (box10672_12_gram9_left.bind (run row10672Orientation.signs 32 0x4310409880949062923132a0214060a8a0968694a0949062a391a97192319031403142a032a060a86498a794869493847193a391a97164986497a79486947493214043106498649786949384749371937491a971403142a04310649864978694938474937193403143106497938474934031431093844031743043107093a34190314031431074914391403191844381a0818031)) = box10672_12_gram10_run0 := by decide +kernel

private def box10672_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram10_run0.bind (run row10672Orientation.signs 32 0x4310409880949062923132a0214060a8a0968694a0949062a391a97192319031403142a032a060a86498a794869493847193a391a97164986497a79486947493214043106498649786949384749371937491a971))).map Grid.toRows)
private def box10672_12_gram10_run32 : Option (Grid 12) := box10672_12_gram10_run32Rows.map Grid.ofRows
private theorem box10672_12_gram10_run32_eq : (box10672_12_gram10_run0.bind (run row10672Orientation.signs 32 0x4310409880949062923132a0214060a8a0968694a0949062a391a97192319031403142a032a060a86498a794869493847193a391a97164986497a79486947493214043106498649786949384749371937491a971)) = box10672_12_gram10_run32 := by decide +kernel

private def box10672_12_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram10_run32.bind (run row10672Orientation.signs 10 0x4310409880949062923132a0214060a8a0968694))).map Grid.toRows)
private def box10672_12_gram10_run64 : Option (Grid 12) := box10672_12_gram10_run64Rows.map Grid.ofRows
private theorem box10672_12_gram10_run64_eq : (box10672_12_gram10_run32.bind (run row10672Orientation.signs 10 0x4310409880949062923132a0214060a8a0968694)) = box10672_12_gram10_run64 := by decide +kernel

private theorem box10672_12_gram10_run : box10672_12_gram9_left.bind (run row10672Orientation.signs 74 0x4310409880949062923132a0214060a8a0968694a0949062a391a97192319031403142a032a060a86498a794869493847193a391a97164986497a79486947493214043106498649786949384749371937491a971403142a04310649864978694938474937193403143106497938474934031431093844031743043107093a34190314031431074914391403191844381a0818031) = box10672_12_gram10_run64 :=
  run_from_eq row10672Orientation.signs 32 42 0x4310409880949062923132a0214060a8a0968694a0949062a391a97192319031403142a032a060a86498a794869493847193a391a97164986497a79486947493214043106498649786949384749371937491a971403142a04310649864978694938474937193403143106497938474934031431093844031743043107093a34190314031431074914391403191844381a0818031 box10672_12_gram10_run0_eq (run_from_eq row10672Orientation.signs 32 10 0x4310409880949062923132a0214060a8a0968694a0949062a391a97192319031403142a032a060a86498a794869493847193a391a97164986497a79486947493214043106498649786949384749371937491a971 box10672_12_gram10_run32_eq (box10672_12_gram10_run64_eq))

def box10672_12_gram10 : Tree 12 := .close 74 0x4310409880949062923132a0214060a8a0968694a0949062a391a97192319031403142a032a060a86498a794869493847193a391a97164986497a79486947493214043106498649786949384749371937491a971403142a04310649864978694938474937193403143106497938474934031431093844031743043107093a34190314031431074914391403191844381a0818031
private theorem box10672_12_gram10_checked : box10672_12_gram10.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box10672_12_gram10_run (by decide +kernel)

private def box10672_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram9_right.bind (run row10672Orientation.signs 6 0x4031a7914391a94191844381))).map Grid.toRows)
private def box10672_12_gram11_run0 : Option (Grid 12) := box10672_12_gram11_run0Rows.map Grid.ofRows
private theorem box10672_12_gram11_run0_eq : (box10672_12_gram9_right.bind (run row10672Orientation.signs 6 0x4031a7914391a94191844381)) = box10672_12_gram11_run0 := by decide +kernel

private theorem box10672_12_gram11_run : box10672_12_gram9_right.bind (run row10672Orientation.signs 6 0x4031a7914391a94191844381) = box10672_12_gram11_run0 :=
  box10672_12_gram11_run0_eq

private def box10672_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram11_run0 0 0 1 10 (97379342164345) false).map Grid.toRows)
private def box10672_12_gram11_left : Option (Grid 12) := box10672_12_gram11_leftRows.map Grid.ofRows
private theorem box10672_12_gram11_left_eq : splitChild? row10672Orientation.signs box10672_12_gram11_run0 0 0 1 10 (97379342164345) false = box10672_12_gram11_left := by decide +kernel

private def box10672_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram11_run0 0 0 1 10 (97379342164345) true).map Grid.toRows)
private def box10672_12_gram11_right : Option (Grid 12) := box10672_12_gram11_rightRows.map Grid.ofRows
private theorem box10672_12_gram11_right_eq : splitChild? row10672Orientation.signs box10672_12_gram11_run0 0 0 1 10 (97379342164345) true = box10672_12_gram11_right := by decide +kernel

private def box10672_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram11_left.bind (run row10672Orientation.signs 27 0x72a172612130321072ba21a961a7619797a6a29691a47193a791a9712130321061a921a997a6a29661a4719397a192a1a791a971a941))).map Grid.toRows)
private def box10672_12_gram12_run0 : Option (Grid 12) := box10672_12_gram12_run0Rows.map Grid.ofRows
private theorem box10672_12_gram12_run0_eq : (box10672_12_gram11_left.bind (run row10672Orientation.signs 27 0x72a172612130321072ba21a961a7619797a6a29691a47193a791a9712130321061a921a997a6a29661a4719397a192a1a791a971a941)) = box10672_12_gram12_run0 := by decide +kernel

private theorem box10672_12_gram12_run : box10672_12_gram11_left.bind (run row10672Orientation.signs 27 0x72a172612130321072ba21a961a7619797a6a29691a47193a791a9712130321061a921a997a6a29661a4719397a192a1a791a971a941) = box10672_12_gram12_run0 :=
  box10672_12_gram12_run0_eq

def box10672_12_gram12 : Tree 12 := .close 27 0x72a172612130321072ba21a961a7619797a6a29691a47193a791a9712130321061a921a997a6a29661a4719397a192a1a791a971a941
private theorem box10672_12_gram12_checked : box10672_12_gram12.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box10672_12_gram12_run (by decide +kernel)

private def box10672_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram11_right.bind (run row10672Orientation.signs 31 0xa82082a9a09490a29062a042a9719231823142a02130321021a960a8a2964296a89486947193a97192312130321064a921a997a692a1a791a971a941a041))).map Grid.toRows)
private def box10672_12_gram13_run0 : Option (Grid 12) := box10672_12_gram13_run0Rows.map Grid.ofRows
private theorem box10672_12_gram13_run0_eq : (box10672_12_gram11_right.bind (run row10672Orientation.signs 31 0xa82082a9a09490a29062a042a9719231823142a02130321021a960a8a2964296a89486947193a97192312130321064a921a997a692a1a791a971a941a041)) = box10672_12_gram13_run0 := by decide +kernel

private theorem box10672_12_gram13_run : box10672_12_gram11_right.bind (run row10672Orientation.signs 31 0xa82082a9a09490a29062a042a9719231823142a02130321021a960a8a2964296a89486947193a97192312130321064a921a997a692a1a791a971a941a041) = box10672_12_gram13_run0 :=
  box10672_12_gram13_run0_eq

def box10672_12_gram13 : Tree 12 := .close 31 0xa82082a9a09490a29062a042a9719231823142a02130321021a960a8a2964296a89486947193a97192312130321064a921a997a692a1a791a971a941a041
private theorem box10672_12_gram13_checked : box10672_12_gram13.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box10672_12_gram13_run (by decide +kernel)

def box10672_12_gram11 : Tree 12 := .split 6 0x4031a7914391a94191844381 1 10 (97379342164345) box10672_12_gram12 box10672_12_gram13
private theorem box10672_12_gram11_checked : box10672_12_gram11.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box10672_12_gram11_run box10672_12_gram11_left_eq box10672_12_gram11_right_eq box10672_12_gram12_checked box10672_12_gram13_checked

def box10672_12_gram9 : Tree 12 := .split 1 0xa041 1 8 (180770623602519) box10672_12_gram10 box10672_12_gram11
private theorem box10672_12_gram9_checked : box10672_12_gram9.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box10672_12_gram9_run box10672_12_gram9_left_eq box10672_12_gram9_right_eq box10672_12_gram10_checked box10672_12_gram11_checked

def box10672_12_gram3 : Tree 12 := .split 2 0x43919184 1 10 (75137100611486) box10672_12_gram4 box10672_12_gram9
private theorem box10672_12_gram3_checked : box10672_12_gram3.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box10672_12_gram3_run box10672_12_gram3_left_eq box10672_12_gram3_right_eq box10672_12_gram4_checked box10672_12_gram9_checked

def box10672_12_gram1 : Tree 12 := .split 5 0x81434310403143104031 1 8 (152950697276398) box10672_12_gram2 box10672_12_gram3
private theorem box10672_12_gram1_checked : box10672_12_gram1.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box10672_12_gram1_run box10672_12_gram1_left_eq box10672_12_gram1_right_eq box10672_12_gram2_checked box10672_12_gram3_checked

private def box10672_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram0_right.bind (run row10672Orientation.signs 5 0x81434310403143104031))).map Grid.toRows)
private def box10672_12_gram14_run0 : Option (Grid 12) := box10672_12_gram14_run0Rows.map Grid.ofRows
private theorem box10672_12_gram14_run0_eq : (box10672_12_gram0_right.bind (run row10672Orientation.signs 5 0x81434310403143104031)) = box10672_12_gram14_run0 := by decide +kernel

private theorem box10672_12_gram14_run : box10672_12_gram0_right.bind (run row10672Orientation.signs 5 0x81434310403143104031) = box10672_12_gram14_run0 :=
  box10672_12_gram14_run0_eq

private def box10672_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram14_run0 0 0 1 8 (152950697276398) false).map Grid.toRows)
private def box10672_12_gram14_left : Option (Grid 12) := box10672_12_gram14_leftRows.map Grid.ofRows
private theorem box10672_12_gram14_left_eq : splitChild? row10672Orientation.signs box10672_12_gram14_run0 0 0 1 8 (152950697276398) false = box10672_12_gram14_left := by decide +kernel

private def box10672_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram14_run0 0 0 1 8 (152950697276398) true).map Grid.toRows)
private def box10672_12_gram14_right : Option (Grid 12) := box10672_12_gram14_rightRows.map Grid.ofRows
private theorem box10672_12_gram14_right_eq : splitChild? row10672Orientation.signs box10672_12_gram14_run0 0 0 1 8 (152950697276398) true = box10672_12_gram14_right := by decide +kernel

private def box10672_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram14_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_12_gram15_run0 : Option (Grid 12) := box10672_12_gram15_run0Rows.map Grid.ofRows
private theorem box10672_12_gram15_run0_eq : (box10672_12_gram14_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_12_gram15_run0 := by decide +kernel

private theorem box10672_12_gram15_run : box10672_12_gram14_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_12_gram15_run0 :=
  box10672_12_gram15_run0_eq

def box10672_12_gram15 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_12_gram15_checked : box10672_12_gram15.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box10672_12_gram15_run (by decide +kernel)

private theorem box10672_12_gram16_run : box10672_12_gram14_right.bind (run row10672Orientation.signs 0 0x0) = box10672_12_gram14_right :=
  run_from_zero row10672Orientation.signs 0 box10672_12_gram14_right

private def box10672_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram14_right 0 0 1 10 (164106066822922) false).map Grid.toRows)
private def box10672_12_gram16_left : Option (Grid 12) := box10672_12_gram16_leftRows.map Grid.ofRows
private theorem box10672_12_gram16_left_eq : splitChild? row10672Orientation.signs box10672_12_gram14_right 0 0 1 10 (164106066822922) false = box10672_12_gram16_left := by decide +kernel

private def box10672_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram14_right 0 0 1 10 (164106066822922) true).map Grid.toRows)
private def box10672_12_gram16_right : Option (Grid 12) := box10672_12_gram16_rightRows.map Grid.ofRows
private theorem box10672_12_gram16_right_eq : splitChild? row10672Orientation.signs box10672_12_gram14_right 0 0 1 10 (164106066822922) true = box10672_12_gram16_right := by decide +kernel

private theorem box10672_12_gram17_run : box10672_12_gram16_left.bind (run row10672Orientation.signs 0 0x0) = box10672_12_gram16_left :=
  run_from_zero row10672Orientation.signs 0 box10672_12_gram16_left

private def box10672_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram16_left 0 0 1 8 (180770623602519) false).map Grid.toRows)
private def box10672_12_gram17_left : Option (Grid 12) := box10672_12_gram17_leftRows.map Grid.ofRows
private theorem box10672_12_gram17_left_eq : splitChild? row10672Orientation.signs box10672_12_gram16_left 0 0 1 8 (180770623602519) false = box10672_12_gram17_left := by decide +kernel

private def box10672_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram16_left 0 0 1 8 (180770623602519) true).map Grid.toRows)
private def box10672_12_gram17_right : Option (Grid 12) := box10672_12_gram17_rightRows.map Grid.ofRows
private theorem box10672_12_gram17_right_eq : splitChild? row10672Orientation.signs box10672_12_gram16_left 0 0 1 8 (180770623602519) true = box10672_12_gram17_right := by decide +kernel

private def box10672_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram17_left.bind (run row10672Orientation.signs 32 0x60936392609290629231903132402140429664a542a0a5406498869493846093509292319031403121404310321064a59384403142a09580a540214043105084403142a04310403143104391a081a04190314031918443818031))).map Grid.toRows)
private def box10672_12_gram18_run0 : Option (Grid 12) := box10672_12_gram18_run0Rows.map Grid.ofRows
private theorem box10672_12_gram18_run0_eq : (box10672_12_gram17_left.bind (run row10672Orientation.signs 32 0x60936392609290629231903132402140429664a542a0a5406498869493846093509292319031403121404310321064a59384403142a09580a540214043105084403142a04310403143104391a081a04190314031918443818031)) = box10672_12_gram18_run0 := by decide +kernel

private def box10672_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram18_run0.bind (run row10672Orientation.signs 13 0x60936392609290629231903132402140429664a542a0a5406498))).map Grid.toRows)
private def box10672_12_gram18_run32 : Option (Grid 12) := box10672_12_gram18_run32Rows.map Grid.ofRows
private theorem box10672_12_gram18_run32_eq : (box10672_12_gram18_run0.bind (run row10672Orientation.signs 13 0x60936392609290629231903132402140429664a542a0a5406498)) = box10672_12_gram18_run32 := by decide +kernel

private theorem box10672_12_gram18_run : box10672_12_gram17_left.bind (run row10672Orientation.signs 45 0x60936392609290629231903132402140429664a542a0a5406498869493846093509292319031403121404310321064a59384403142a09580a540214043105084403142a04310403143104391a081a04190314031918443818031) = box10672_12_gram18_run32 :=
  run_from_eq row10672Orientation.signs 32 13 0x60936392609290629231903132402140429664a542a0a5406498869493846093509292319031403121404310321064a59384403142a09580a540214043105084403142a04310403143104391a081a04190314031918443818031 box10672_12_gram18_run0_eq (box10672_12_gram18_run32_eq)

def box10672_12_gram18 : Tree 12 := .close 45 0x60936392609290629231903132402140429664a542a0a5406498869493846093509292319031403121404310321064a59384403142a09580a540214043105084403142a04310403143104391a081a04190314031918443818031
private theorem box10672_12_gram18_checked : box10672_12_gram18.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box10672_12_gram18_run (by decide +kernel)

private def box10672_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram17_right.bind (run row10672Orientation.signs 2 0x90319184))).map Grid.toRows)
private def box10672_12_gram19_run0 : Option (Grid 12) := box10672_12_gram19_run0Rows.map Grid.ofRows
private theorem box10672_12_gram19_run0_eq : (box10672_12_gram17_right.bind (run row10672Orientation.signs 2 0x90319184)) = box10672_12_gram19_run0 := by decide +kernel

private theorem box10672_12_gram19_run : box10672_12_gram17_right.bind (run row10672Orientation.signs 2 0x90319184) = box10672_12_gram19_run0 :=
  box10672_12_gram19_run0_eq

private def box10672_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram19_run0 0 0 1 10 (141863825270063) false).map Grid.toRows)
private def box10672_12_gram19_left : Option (Grid 12) := box10672_12_gram19_leftRows.map Grid.ofRows
private theorem box10672_12_gram19_left_eq : splitChild? row10672Orientation.signs box10672_12_gram19_run0 0 0 1 10 (141863825270063) false = box10672_12_gram19_left := by decide +kernel

private def box10672_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram19_run0 0 0 1 10 (141863825270063) true).map Grid.toRows)
private def box10672_12_gram19_right : Option (Grid 12) := box10672_12_gram19_rightRows.map Grid.ofRows
private theorem box10672_12_gram19_right_eq : splitChild? row10672Orientation.signs box10672_12_gram19_run0 0 0 1 10 (141863825270063) true = box10672_12_gram19_right := by decide +kernel

private def box10672_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram19_left.bind (run row10672Orientation.signs 18 0xa210217661a4a092729192312130321064a972a932a921a9a39792a3a791a391a941a041))).map Grid.toRows)
private def box10672_12_gram20_run0 : Option (Grid 12) := box10672_12_gram20_run0Rows.map Grid.ofRows
private theorem box10672_12_gram20_run0_eq : (box10672_12_gram19_left.bind (run row10672Orientation.signs 18 0xa210217661a4a092729192312130321064a972a932a921a9a39792a3a791a391a941a041)) = box10672_12_gram20_run0 := by decide +kernel

private theorem box10672_12_gram20_run : box10672_12_gram19_left.bind (run row10672Orientation.signs 18 0xa210217661a4a092729192312130321064a972a932a921a9a39792a3a791a391a941a041) = box10672_12_gram20_run0 :=
  box10672_12_gram20_run0_eq

def box10672_12_gram20 : Tree 12 := .close 18 0xa210217661a4a092729192312130321064a972a932a921a9a39792a3a791a391a941a041
private theorem box10672_12_gram20_checked : box10672_12_gram20.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box10672_12_gram20_run (by decide +kernel)

private def box10672_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram19_right.bind (run row10672Orientation.signs 1 0xa041))).map Grid.toRows)
private def box10672_12_gram21_run0 : Option (Grid 12) := box10672_12_gram21_run0Rows.map Grid.ofRows
private theorem box10672_12_gram21_run0_eq : (box10672_12_gram19_right.bind (run row10672Orientation.signs 1 0xa041)) = box10672_12_gram21_run0 := by decide +kernel

private theorem box10672_12_gram21_run : box10672_12_gram19_right.bind (run row10672Orientation.signs 1 0xa041) = box10672_12_gram21_run0 :=
  box10672_12_gram21_run0_eq

private def box10672_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram21_run0 0 0 1 8 (194680586765579) false).map Grid.toRows)
private def box10672_12_gram21_left : Option (Grid 12) := box10672_12_gram21_leftRows.map Grid.ofRows
private theorem box10672_12_gram21_left_eq : splitChild? row10672Orientation.signs box10672_12_gram21_run0 0 0 1 8 (194680586765579) false = box10672_12_gram21_left := by decide +kernel

private def box10672_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram21_run0 0 0 1 8 (194680586765579) true).map Grid.toRows)
private def box10672_12_gram21_right : Option (Grid 12) := box10672_12_gram21_rightRows.map Grid.ofRows
private theorem box10672_12_gram21_right_eq : splitChild? row10672Orientation.signs box10672_12_gram21_run0 0 0 1 8 (194680586765579) true = box10672_12_gram21_right := by decide +kernel

private def box10672_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram21_left.bind (run row10672Orientation.signs 10 0x321032a921a992a3a3919381a94121a09184a981))).map Grid.toRows)
private def box10672_12_gram22_run0 : Option (Grid 12) := box10672_12_gram22_run0Rows.map Grid.ofRows
private theorem box10672_12_gram22_run0_eq : (box10672_12_gram21_left.bind (run row10672Orientation.signs 10 0x321032a921a992a3a3919381a94121a09184a981)) = box10672_12_gram22_run0 := by decide +kernel

private theorem box10672_12_gram22_run : box10672_12_gram21_left.bind (run row10672Orientation.signs 10 0x321032a921a992a3a3919381a94121a09184a981) = box10672_12_gram22_run0 :=
  box10672_12_gram22_run0_eq

def box10672_12_gram22 : Tree 12 := .close 10 0x321032a921a992a3a3919381a94121a09184a981
private theorem box10672_12_gram22_checked : box10672_12_gram22.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box10672_12_gram22_run (by decide +kernel)

private def box10672_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram21_right.bind (run row10672Orientation.signs 19 0x321032a993a8a896219661a4869492a3a391a94121a064a961a89184a943a391a9814381a841))).map Grid.toRows)
private def box10672_12_gram23_run0 : Option (Grid 12) := box10672_12_gram23_run0Rows.map Grid.ofRows
private theorem box10672_12_gram23_run0_eq : (box10672_12_gram21_right.bind (run row10672Orientation.signs 19 0x321032a993a8a896219661a4869492a3a391a94121a064a961a89184a943a391a9814381a841)) = box10672_12_gram23_run0 := by decide +kernel

private theorem box10672_12_gram23_run : box10672_12_gram21_right.bind (run row10672Orientation.signs 19 0x321032a993a8a896219661a4869492a3a391a94121a064a961a89184a943a391a9814381a841) = box10672_12_gram23_run0 :=
  box10672_12_gram23_run0_eq

def box10672_12_gram23 : Tree 12 := .close 19 0x321032a993a8a896219661a4869492a3a391a94121a064a961a89184a943a391a9814381a841
private theorem box10672_12_gram23_checked : box10672_12_gram23.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box10672_12_gram23_run (by decide +kernel)

def box10672_12_gram21 : Tree 12 := .split 1 0xa041 1 8 (194680586765579) box10672_12_gram22 box10672_12_gram23
private theorem box10672_12_gram21_checked : box10672_12_gram21.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box10672_12_gram21_run box10672_12_gram21_left_eq box10672_12_gram21_right_eq box10672_12_gram22_checked box10672_12_gram23_checked

def box10672_12_gram19 : Tree 12 := .split 2 0x90319184 1 10 (141863825270063) box10672_12_gram20 box10672_12_gram21
private theorem box10672_12_gram19_checked : box10672_12_gram19.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box10672_12_gram19_run box10672_12_gram19_left_eq box10672_12_gram19_right_eq box10672_12_gram20_checked box10672_12_gram21_checked

def box10672_12_gram17 : Tree 12 := .split 0 0x0 1 8 (180770623602519) box10672_12_gram18 box10672_12_gram19
private theorem box10672_12_gram17_checked : box10672_12_gram17.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box10672_12_gram17_run box10672_12_gram17_left_eq box10672_12_gram17_right_eq box10672_12_gram18_checked box10672_12_gram19_checked

private def box10672_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram16_right.bind (run row10672Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box10672_12_gram24_run0 : Option (Grid 12) := box10672_12_gram24_run0Rows.map Grid.ofRows
private theorem box10672_12_gram24_run0_eq : (box10672_12_gram16_right.bind (run row10672Orientation.signs 1 0x51a4)) = box10672_12_gram24_run0 := by decide +kernel

private theorem box10672_12_gram24_run : box10672_12_gram16_right.bind (run row10672Orientation.signs 1 0x51a4) = box10672_12_gram24_run0 :=
  box10672_12_gram24_run0_eq

private def box10672_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram24_run0 0 0 1 8 (180770623602519) false).map Grid.toRows)
private def box10672_12_gram24_left : Option (Grid 12) := box10672_12_gram24_leftRows.map Grid.ofRows
private theorem box10672_12_gram24_left_eq : splitChild? row10672Orientation.signs box10672_12_gram24_run0 0 0 1 8 (180770623602519) false = box10672_12_gram24_left := by decide +kernel

private def box10672_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram24_run0 0 0 1 8 (180770623602519) true).map Grid.toRows)
private def box10672_12_gram24_right : Option (Grid 12) := box10672_12_gram24_rightRows.map Grid.ofRows
private theorem box10672_12_gram24_right_eq : splitChild? row10672Orientation.signs box10672_12_gram24_run0 0 0 1 8 (180770623602519) true = box10672_12_gram24_right := by decide +kernel

private def box10672_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram24_left.bind (run row10672Orientation.signs 21 0x70527591729192319721213032a99384a943a391a34143109384403143104391a9814031519891844381))).map Grid.toRows)
private def box10672_12_gram25_run0 : Option (Grid 12) := box10672_12_gram25_run0Rows.map Grid.ofRows
private theorem box10672_12_gram25_run0_eq : (box10672_12_gram24_left.bind (run row10672Orientation.signs 21 0x70527591729192319721213032a99384a943a391a34143109384403143104391a9814031519891844381)) = box10672_12_gram25_run0 := by decide +kernel

private theorem box10672_12_gram25_run : box10672_12_gram24_left.bind (run row10672Orientation.signs 21 0x70527591729192319721213032a99384a943a391a34143109384403143104391a9814031519891844381) = box10672_12_gram25_run0 :=
  box10672_12_gram25_run0_eq

def box10672_12_gram25 : Tree 12 := .close 21 0x70527591729192319721213032a99384a943a391a34143109384403143104391a9814031519891844381
private theorem box10672_12_gram25_checked : box10672_12_gram25.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box10672_12_gram25_run (by decide +kernel)

private def box10672_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram24_right.bind (run row10672Orientation.signs 2 0x91844381))).map Grid.toRows)
private def box10672_12_gram26_run0 : Option (Grid 12) := box10672_12_gram26_run0Rows.map Grid.ofRows
private theorem box10672_12_gram26_run0_eq : (box10672_12_gram24_right.bind (run row10672Orientation.signs 2 0x91844381)) = box10672_12_gram26_run0 := by decide +kernel

private theorem box10672_12_gram26_run : box10672_12_gram24_right.bind (run row10672Orientation.signs 2 0x91844381) = box10672_12_gram26_run0 :=
  box10672_12_gram26_run0_eq

private def box10672_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram26_run0 0 0 1 10 (186348308375781) false).map Grid.toRows)
private def box10672_12_gram26_left : Option (Grid 12) := box10672_12_gram26_leftRows.map Grid.ofRows
private theorem box10672_12_gram26_left_eq : splitChild? row10672Orientation.signs box10672_12_gram26_run0 0 0 1 10 (186348308375781) false = box10672_12_gram26_left := by decide +kernel

private def box10672_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram26_run0 0 0 1 10 (186348308375781) true).map Grid.toRows)
private def box10672_12_gram26_right : Option (Grid 12) := box10672_12_gram26_rightRows.map Grid.ofRows
private theorem box10672_12_gram26_right_eq : splitChild? row10672Orientation.signs box10672_12_gram26_run0 0 0 1 10 (186348308375781) true = box10672_12_gram26_right := by decide +kernel

private theorem box10672_12_gram27_run : box10672_12_gram26_left.bind (run row10672Orientation.signs 0 0x0) = box10672_12_gram26_left :=
  run_from_zero row10672Orientation.signs 0 box10672_12_gram26_left

private def box10672_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram26_left 0 0 1 8 (194680586765579) false).map Grid.toRows)
private def box10672_12_gram27_left : Option (Grid 12) := box10672_12_gram27_leftRows.map Grid.ofRows
private theorem box10672_12_gram27_left_eq : splitChild? row10672Orientation.signs box10672_12_gram26_left 0 0 1 8 (194680586765579) false = box10672_12_gram27_left := by decide +kernel

private def box10672_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_12_gram26_left 0 0 1 8 (194680586765579) true).map Grid.toRows)
private def box10672_12_gram27_right : Option (Grid 12) := box10672_12_gram27_rightRows.map Grid.ofRows
private theorem box10672_12_gram27_right_eq : splitChild? row10672Orientation.signs box10672_12_gram26_left 0 0 1 8 (194680586765579) true = box10672_12_gram27_right := by decide +kernel

private def box10672_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram27_left.bind (run row10672Orientation.signs 14 0x7052759172919271213032a951989184a943a391a98193814381a841))).map Grid.toRows)
private def box10672_12_gram28_run0 : Option (Grid 12) := box10672_12_gram28_run0Rows.map Grid.ofRows
private theorem box10672_12_gram28_run0_eq : (box10672_12_gram27_left.bind (run row10672Orientation.signs 14 0x7052759172919271213032a951989184a943a391a98193814381a841)) = box10672_12_gram28_run0 := by decide +kernel

private theorem box10672_12_gram28_run : box10672_12_gram27_left.bind (run row10672Orientation.signs 14 0x7052759172919271213032a951989184a943a391a98193814381a841) = box10672_12_gram28_run0 :=
  box10672_12_gram28_run0_eq

def box10672_12_gram28 : Tree 12 := .close 14 0x7052759172919271213032a951989184a943a391a98193814381a841
private theorem box10672_12_gram28_checked : box10672_12_gram28.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box10672_12_gram28_run (by decide +kernel)

private def box10672_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram27_right.bind (run row10672Orientation.signs 11 0x7052759172919271213032a95198a943a391a9814381))).map Grid.toRows)
private def box10672_12_gram29_run0 : Option (Grid 12) := box10672_12_gram29_run0Rows.map Grid.ofRows
private theorem box10672_12_gram29_run0_eq : (box10672_12_gram27_right.bind (run row10672Orientation.signs 11 0x7052759172919271213032a95198a943a391a9814381)) = box10672_12_gram29_run0 := by decide +kernel

private theorem box10672_12_gram29_run : box10672_12_gram27_right.bind (run row10672Orientation.signs 11 0x7052759172919271213032a95198a943a391a9814381) = box10672_12_gram29_run0 :=
  box10672_12_gram29_run0_eq

def box10672_12_gram29 : Tree 12 := .close 11 0x7052759172919271213032a95198a943a391a9814381
private theorem box10672_12_gram29_checked : box10672_12_gram29.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box10672_12_gram29_run (by decide +kernel)

def box10672_12_gram27 : Tree 12 := .split 0 0x0 1 8 (194680586765579) box10672_12_gram28 box10672_12_gram29
private theorem box10672_12_gram27_checked : box10672_12_gram27.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram26_left = true :=
  Tree.checkToFrom_split_eq box10672_12_gram27_run box10672_12_gram27_left_eq box10672_12_gram27_right_eq box10672_12_gram28_checked box10672_12_gram29_checked

private def box10672_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_12_gram26_right.bind (run row10672Orientation.signs 7 0xa8968694a94164a9a943a391a981))).map Grid.toRows)
private def box10672_12_gram30_run0 : Option (Grid 12) := box10672_12_gram30_run0Rows.map Grid.ofRows
private theorem box10672_12_gram30_run0_eq : (box10672_12_gram26_right.bind (run row10672Orientation.signs 7 0xa8968694a94164a9a943a391a981)) = box10672_12_gram30_run0 := by decide +kernel

private theorem box10672_12_gram30_run : box10672_12_gram26_right.bind (run row10672Orientation.signs 7 0xa8968694a94164a9a943a391a981) = box10672_12_gram30_run0 :=
  box10672_12_gram30_run0_eq

def box10672_12_gram30 : Tree 12 := .close 7 0xa8968694a94164a9a943a391a981
private theorem box10672_12_gram30_checked : box10672_12_gram30.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box10672_12_gram30_run (by decide +kernel)

def box10672_12_gram26 : Tree 12 := .split 2 0x91844381 1 10 (186348308375781) box10672_12_gram27 box10672_12_gram30
private theorem box10672_12_gram26_checked : box10672_12_gram26.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box10672_12_gram26_run box10672_12_gram26_left_eq box10672_12_gram26_right_eq box10672_12_gram27_checked box10672_12_gram30_checked

def box10672_12_gram24 : Tree 12 := .split 1 0x51a4 1 8 (180770623602519) box10672_12_gram25 box10672_12_gram26
private theorem box10672_12_gram24_checked : box10672_12_gram24.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box10672_12_gram24_run box10672_12_gram24_left_eq box10672_12_gram24_right_eq box10672_12_gram25_checked box10672_12_gram26_checked

def box10672_12_gram16 : Tree 12 := .split 0 0x0 1 10 (164106066822922) box10672_12_gram17 box10672_12_gram24
private theorem box10672_12_gram16_checked : box10672_12_gram16.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box10672_12_gram16_run box10672_12_gram16_left_eq box10672_12_gram16_right_eq box10672_12_gram17_checked box10672_12_gram24_checked

def box10672_12_gram14 : Tree 12 := .split 5 0x81434310403143104031 1 8 (152950697276398) box10672_12_gram15 box10672_12_gram16
private theorem box10672_12_gram14_checked : box10672_12_gram14.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box10672_12_gram14_run box10672_12_gram14_left_eq box10672_12_gram14_right_eq box10672_12_gram15_checked box10672_12_gram16_checked

def box10672_12_gram0 : Tree 12 := .split 9 0x32102130321064a543919041403121303210 1 10 (119621583717204) box10672_12_gram1 box10672_12_gram14
private theorem box10672_12_gram0_checked : box10672_12_gram0.checkToFrom row10672Orientation.signs (fun _ => false) box10672_12_start = true :=
  Tree.checkToFrom_split_eq box10672_12_gram0_run box10672_12_gram0_left_eq box10672_12_gram0_right_eq box10672_12_gram1_checked box10672_12_gram14_checked

def box10672_12 : CoherenceTree 12 := .box box10672_12_gram0

theorem box10672_12_checked : box10672_12.withAngles row10672Pattern row10672Orientation.signs row10672Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10672Pattern) (s := row10672Orientation.signs) (cuts := row10672Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box10672_12_gram0)
    box10672_12_start_eq box10672_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
