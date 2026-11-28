module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12906 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12906_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12906Pattern row12906Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box12906_14_start : Option (Grid 12) := box12906_14_startRows.map Grid.ofRows
private theorem box12906_14_start_eq : (some (angleStart row12906Pattern row12906Cuts (208959985835573, 209329421742506))) = box12906_14_start := by decide +kernel

private def box12906_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_start.bind (run row12906Orientation.signs 10 0x42a992a6a29665922130321092a62130321061a4))).map Grid.toRows)
private def box12906_14_gram0_run0 : Option (Grid 12) := box12906_14_gram0_run0Rows.map Grid.ofRows
private theorem box12906_14_gram0_run0_eq : (box12906_14_start.bind (run row12906Orientation.signs 10 0x42a992a6a29665922130321092a62130321061a4)) = box12906_14_gram0_run0 := by decide +kernel

private theorem box12906_14_gram0_run : box12906_14_start.bind (run row12906Orientation.signs 10 0x42a992a6a29665922130321092a62130321061a4) = box12906_14_gram0_run0 :=
  box12906_14_gram0_run0_eq

private def box12906_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram0_run0 0 0 0 6 (119053892000608) false).map Grid.toRows)
private def box12906_14_gram0_left : Option (Grid 12) := box12906_14_gram0_leftRows.map Grid.ofRows
private theorem box12906_14_gram0_left_eq : splitChild? row12906Orientation.signs box12906_14_gram0_run0 0 0 0 6 (119053892000608) false = box12906_14_gram0_left := by decide +kernel

private def box12906_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram0_run0 0 0 0 6 (119053892000608) true).map Grid.toRows)
private def box12906_14_gram0_right : Option (Grid 12) := box12906_14_gram0_rightRows.map Grid.ofRows
private theorem box12906_14_gram0_right_eq : splitChild? row12906Orientation.signs box12906_14_gram0_run0 0 0 0 6 (119053892000608) true = box12906_14_gram0_right := by decide +kernel

private theorem box12906_14_gram1_run : box12906_14_gram0_left.bind (run row12906Orientation.signs 0 0x0) = box12906_14_gram0_left :=
  run_from_zero row12906Orientation.signs 0 box12906_14_gram0_left

private def box12906_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram0_left 0 0 0 4 (101679513696655) false).map Grid.toRows)
private def box12906_14_gram1_left : Option (Grid 12) := box12906_14_gram1_leftRows.map Grid.ofRows
private theorem box12906_14_gram1_left_eq : splitChild? row12906Orientation.signs box12906_14_gram0_left 0 0 0 4 (101679513696655) false = box12906_14_gram1_left := by decide +kernel

private def box12906_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram0_left 0 0 0 4 (101679513696655) true).map Grid.toRows)
private def box12906_14_gram1_right : Option (Grid 12) := box12906_14_gram1_rightRows.map Grid.ofRows
private theorem box12906_14_gram1_right_eq : splitChild? row12906Orientation.signs box12906_14_gram0_left 0 0 0 4 (101679513696655) true = box12906_14_gram1_right := by decide +kernel

private theorem box12906_14_gram2_run : box12906_14_gram1_left.bind (run row12906Orientation.signs 0 0x0) = box12906_14_gram1_left :=
  run_from_zero row12906Orientation.signs 0 box12906_14_gram1_left

private def box12906_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram1_left 0 0 0 6 (73916127129659) false).map Grid.toRows)
private def box12906_14_gram2_left : Option (Grid 12) := box12906_14_gram2_leftRows.map Grid.ofRows
private theorem box12906_14_gram2_left_eq : splitChild? row12906Orientation.signs box12906_14_gram1_left 0 0 0 6 (73916127129659) false = box12906_14_gram2_left := by decide +kernel

private def box12906_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram1_left 0 0 0 6 (73916127129659) true).map Grid.toRows)
private def box12906_14_gram2_right : Option (Grid 12) := box12906_14_gram2_rightRows.map Grid.ofRows
private theorem box12906_14_gram2_right_eq : splitChild? row12906Orientation.signs box12906_14_gram1_left 0 0 0 6 (73916127129659) true = box12906_14_gram2_right := by decide +kernel

private def box12906_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram2_left.bind (run row12906Orientation.signs 4 0x86a4869484608640))).map Grid.toRows)
private def box12906_14_gram3_run0 : Option (Grid 12) := box12906_14_gram3_run0Rows.map Grid.ofRows
private theorem box12906_14_gram3_run0_eq : (box12906_14_gram2_left.bind (run row12906Orientation.signs 4 0x86a4869484608640)) = box12906_14_gram3_run0 := by decide +kernel

private theorem box12906_14_gram3_run : box12906_14_gram2_left.bind (run row12906Orientation.signs 4 0x86a4869484608640) = box12906_14_gram3_run0 :=
  box12906_14_gram3_run0_eq

def box12906_14_gram3 : Tree 12 := .close 4 0x86a4869484608640
private theorem box12906_14_gram3_checked : box12906_14_gram3.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box12906_14_gram3_run (by decide +kernel)

private def box12906_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram2_right.bind (run row12906Orientation.signs 2 0x63806320))).map Grid.toRows)
private def box12906_14_gram4_run0 : Option (Grid 12) := box12906_14_gram4_run0Rows.map Grid.ofRows
private theorem box12906_14_gram4_run0_eq : (box12906_14_gram2_right.bind (run row12906Orientation.signs 2 0x63806320)) = box12906_14_gram4_run0 := by decide +kernel

private theorem box12906_14_gram4_run : box12906_14_gram2_right.bind (run row12906Orientation.signs 2 0x63806320) = box12906_14_gram4_run0 :=
  box12906_14_gram4_run0_eq

private def box12906_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram4_run0 0 0 0 4 (65228937977682) false).map Grid.toRows)
private def box12906_14_gram4_left : Option (Grid 12) := box12906_14_gram4_leftRows.map Grid.ofRows
private theorem box12906_14_gram4_left_eq : splitChild? row12906Orientation.signs box12906_14_gram4_run0 0 0 0 4 (65228937977682) false = box12906_14_gram4_left := by decide +kernel

private def box12906_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram4_run0 0 0 0 4 (65228937977682) true).map Grid.toRows)
private def box12906_14_gram4_right : Option (Grid 12) := box12906_14_gram4_rightRows.map Grid.ofRows
private theorem box12906_14_gram4_right_eq : splitChild? row12906Orientation.signs box12906_14_gram4_run0 0 0 0 4 (65228937977682) true = box12906_14_gram4_right := by decide +kernel

private def box12906_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram4_left.bind (run row12906Orientation.signs 15 0x613232a1a2613261213061203210639893a4a36493648640634021404320))).map Grid.toRows)
private def box12906_14_gram5_run0 : Option (Grid 12) := box12906_14_gram5_run0Rows.map Grid.ofRows
private theorem box12906_14_gram5_run0_eq : (box12906_14_gram4_left.bind (run row12906Orientation.signs 15 0x613232a1a2613261213061203210639893a4a36493648640634021404320)) = box12906_14_gram5_run0 := by decide +kernel

private theorem box12906_14_gram5_run : box12906_14_gram4_left.bind (run row12906Orientation.signs 15 0x613232a1a2613261213061203210639893a4a36493648640634021404320) = box12906_14_gram5_run0 :=
  box12906_14_gram5_run0_eq

def box12906_14_gram5 : Tree 12 := .close 15 0x613232a1a2613261213061203210639893a4a36493648640634021404320
private theorem box12906_14_gram5_checked : box12906_14_gram5.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box12906_14_gram5_run (by decide +kernel)

private def box12906_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram4_right.bind (run row12906Orientation.signs 14 0x316061406320609490644061904191a690a6a064a063614363404310))).map Grid.toRows)
private def box12906_14_gram6_run0 : Option (Grid 12) := box12906_14_gram6_run0Rows.map Grid.ofRows
private theorem box12906_14_gram6_run0_eq : (box12906_14_gram4_right.bind (run row12906Orientation.signs 14 0x316061406320609490644061904191a690a6a064a063614363404310)) = box12906_14_gram6_run0 := by decide +kernel

private theorem box12906_14_gram6_run : box12906_14_gram4_right.bind (run row12906Orientation.signs 14 0x316061406320609490644061904191a690a6a064a063614363404310) = box12906_14_gram6_run0 :=
  box12906_14_gram6_run0_eq

def box12906_14_gram6 : Tree 12 := .close 14 0x316061406320609490644061904191a690a6a064a063614363404310
private theorem box12906_14_gram6_checked : box12906_14_gram6.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box12906_14_gram6_run (by decide +kernel)

def box12906_14_gram4 : Tree 12 := .split 2 0x63806320 0 4 (65228937977682) box12906_14_gram5 box12906_14_gram6
private theorem box12906_14_gram4_checked : box12906_14_gram4.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box12906_14_gram4_run box12906_14_gram4_left_eq box12906_14_gram4_right_eq box12906_14_gram5_checked box12906_14_gram6_checked

def box12906_14_gram2 : Tree 12 := .split 0 0x0 0 6 (73916127129659) box12906_14_gram3 box12906_14_gram4
private theorem box12906_14_gram2_checked : box12906_14_gram2.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box12906_14_gram2_run box12906_14_gram2_left_eq box12906_14_gram2_right_eq box12906_14_gram3_checked box12906_14_gram4_checked

private def box12906_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram1_right.bind (run row12906Orientation.signs 9 0x643163406140403163808640431040314310))).map Grid.toRows)
private def box12906_14_gram7_run0 : Option (Grid 12) := box12906_14_gram7_run0Rows.map Grid.ofRows
private theorem box12906_14_gram7_run0_eq : (box12906_14_gram1_right.bind (run row12906Orientation.signs 9 0x643163406140403163808640431040314310)) = box12906_14_gram7_run0 := by decide +kernel

private theorem box12906_14_gram7_run : box12906_14_gram1_right.bind (run row12906Orientation.signs 9 0x643163406140403163808640431040314310) = box12906_14_gram7_run0 :=
  box12906_14_gram7_run0_eq

def box12906_14_gram7 : Tree 12 := .close 9 0x643163406140403163808640431040314310
private theorem box12906_14_gram7_checked : box12906_14_gram7.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box12906_14_gram7_run (by decide +kernel)

def box12906_14_gram1 : Tree 12 := .split 0 0x0 0 4 (101679513696655) box12906_14_gram2 box12906_14_gram7
private theorem box12906_14_gram1_checked : box12906_14_gram1.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12906_14_gram1_run box12906_14_gram1_left_eq box12906_14_gram1_right_eq box12906_14_gram2_checked box12906_14_gram7_checked

private def box12906_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram0_right.bind (run row12906Orientation.signs 1 0x6320))).map Grid.toRows)
private def box12906_14_gram8_run0 : Option (Grid 12) := box12906_14_gram8_run0Rows.map Grid.ofRows
private theorem box12906_14_gram8_run0_eq : (box12906_14_gram0_right.bind (run row12906Orientation.signs 1 0x6320)) = box12906_14_gram8_run0 := by decide +kernel

private theorem box12906_14_gram8_run : box12906_14_gram0_right.bind (run row12906Orientation.signs 1 0x6320) = box12906_14_gram8_run0 :=
  box12906_14_gram8_run0_eq

private def box12906_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram8_run0 0 0 0 4 (101679513696655) false).map Grid.toRows)
private def box12906_14_gram8_left : Option (Grid 12) := box12906_14_gram8_leftRows.map Grid.ofRows
private theorem box12906_14_gram8_left_eq : splitChild? row12906Orientation.signs box12906_14_gram8_run0 0 0 0 4 (101679513696655) false = box12906_14_gram8_left := by decide +kernel

private def box12906_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram8_run0 0 0 0 4 (101679513696655) true).map Grid.toRows)
private def box12906_14_gram8_right : Option (Grid 12) := box12906_14_gram8_rightRows.map Grid.ofRows
private theorem box12906_14_gram8_right_eq : splitChild? row12906Orientation.signs box12906_14_gram8_run0 0 0 0 4 (101679513696655) true = box12906_14_gram8_right := by decide +kernel

private theorem box12906_14_gram9_run : box12906_14_gram8_left.bind (run row12906Orientation.signs 0 0x0) = box12906_14_gram8_left :=
  run_from_zero row12906Orientation.signs 0 box12906_14_gram8_left

private def box12906_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram8_left 0 0 0 6 (164191656871557) false).map Grid.toRows)
private def box12906_14_gram9_left : Option (Grid 12) := box12906_14_gram9_leftRows.map Grid.ofRows
private theorem box12906_14_gram9_left_eq : splitChild? row12906Orientation.signs box12906_14_gram8_left 0 0 0 6 (164191656871557) false = box12906_14_gram9_left := by decide +kernel

private def box12906_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram8_left 0 0 0 6 (164191656871557) true).map Grid.toRows)
private def box12906_14_gram9_right : Option (Grid 12) := box12906_14_gram9_rightRows.map Grid.ofRows
private theorem box12906_14_gram9_right_eq : splitChild? row12906Orientation.signs box12906_14_gram8_left 0 0 0 6 (164191656871557) true = box12906_14_gram9_right := by decide +kernel

private def box12906_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram9_left.bind (run row12906Orientation.signs 2 0x63808640))).map Grid.toRows)
private def box12906_14_gram10_run0 : Option (Grid 12) := box12906_14_gram10_run0Rows.map Grid.ofRows
private theorem box12906_14_gram10_run0_eq : (box12906_14_gram9_left.bind (run row12906Orientation.signs 2 0x63808640)) = box12906_14_gram10_run0 := by decide +kernel

private theorem box12906_14_gram10_run : box12906_14_gram9_left.bind (run row12906Orientation.signs 2 0x63808640) = box12906_14_gram10_run0 :=
  box12906_14_gram10_run0_eq

private def box12906_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram10_run0 0 0 0 4 (65228937977682) false).map Grid.toRows)
private def box12906_14_gram10_left : Option (Grid 12) := box12906_14_gram10_leftRows.map Grid.ofRows
private theorem box12906_14_gram10_left_eq : splitChild? row12906Orientation.signs box12906_14_gram10_run0 0 0 0 4 (65228937977682) false = box12906_14_gram10_left := by decide +kernel

private def box12906_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram10_run0 0 0 0 4 (65228937977682) true).map Grid.toRows)
private def box12906_14_gram10_right : Option (Grid 12) := box12906_14_gram10_rightRows.map Grid.ofRows
private theorem box12906_14_gram10_right_eq : splitChild? row12906Orientation.signs box12906_14_gram10_run0 0 0 0 4 (65228937977682) true = box12906_14_gram10_right := by decide +kernel

private def box12906_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram10_left.bind (run row12906Orientation.signs 8 0x43203210426363403240214043204210))).map Grid.toRows)
private def box12906_14_gram11_run0 : Option (Grid 12) := box12906_14_gram11_run0Rows.map Grid.ofRows
private theorem box12906_14_gram11_run0_eq : (box12906_14_gram10_left.bind (run row12906Orientation.signs 8 0x43203210426363403240214043204210)) = box12906_14_gram11_run0 := by decide +kernel

private theorem box12906_14_gram11_run : box12906_14_gram10_left.bind (run row12906Orientation.signs 8 0x43203210426363403240214043204210) = box12906_14_gram11_run0 :=
  box12906_14_gram11_run0_eq

def box12906_14_gram11 : Tree 12 := .close 8 0x43203210426363403240214043204210
private theorem box12906_14_gram11_checked : box12906_14_gram11.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box12906_14_gram11_run (by decide +kernel)

private def box12906_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram10_right.bind (run row12906Orientation.signs 32 0xb064b654b054b483b673654360435062b452b352534250426532b271726163214021849063402140213043204210321053b7b3a5b1a57295ba7595a475a4a564a36492649064b18374637263426371632163a54381438043534276a143619041652163214021849063402130612042103210b397b197a3649364a164906442637163216360435142613276a143619041632140212130612032105164426371632163613276a1436160316321213053206120321061949164216321306120321021639143324061209364426363402140213063804260864032404310))).map Grid.toRows)
private def box12906_14_gram12_run0 : Option (Grid 12) := box12906_14_gram12_run0Rows.map Grid.ofRows
private theorem box12906_14_gram12_run0_eq : (box12906_14_gram10_right.bind (run row12906Orientation.signs 32 0xb064b654b054b483b673654360435062b452b352534250426532b271726163214021849063402140213043204210321053b7b3a5b1a57295ba7595a475a4a564a36492649064b18374637263426371632163a54381438043534276a143619041652163214021849063402130612042103210b397b197a3649364a164906442637163216360435142613276a143619041632140212130612032105164426371632163613276a1436160316321213053206120321061949164216321306120321021639143324061209364426363402140213063804260864032404310)) = box12906_14_gram12_run0 := by decide +kernel

private def box12906_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram12_run0.bind (run row12906Orientation.signs 32 0xb064b654b054b483b673654360435062b452b352534250426532b271726163214021849063402140213043204210321053b7b3a5b1a57295ba7595a475a4a564a36492649064b18374637263426371632163a54381438043534276a143619041652163214021849063402130612042103210b397b197a3649364a164906442637163216360435142613276a143619041632140212130612032105164))).map Grid.toRows)
private def box12906_14_gram12_run32 : Option (Grid 12) := box12906_14_gram12_run32Rows.map Grid.ofRows
private theorem box12906_14_gram12_run32_eq : (box12906_14_gram12_run0.bind (run row12906Orientation.signs 32 0xb064b654b054b483b673654360435062b452b352534250426532b271726163214021849063402140213043204210321053b7b3a5b1a57295ba7595a475a4a564a36492649064b18374637263426371632163a54381438043534276a143619041652163214021849063402130612042103210b397b197a3649364a164906442637163216360435142613276a143619041632140212130612032105164)) = box12906_14_gram12_run32 := by decide +kernel

private def box12906_14_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram12_run32.bind (run row12906Orientation.signs 32 0xb064b654b054b483b673654360435062b452b352534250426532b271726163214021849063402140213043204210321053b7b3a5b1a57295ba7595a475a4a564a36492649064b18374637263426371632163a54381438043534276a1))).map Grid.toRows)
private def box12906_14_gram12_run64 : Option (Grid 12) := box12906_14_gram12_run64Rows.map Grid.ofRows
private theorem box12906_14_gram12_run64_eq : (box12906_14_gram12_run32.bind (run row12906Orientation.signs 32 0xb064b654b054b483b673654360435062b452b352534250426532b271726163214021849063402140213043204210321053b7b3a5b1a57295ba7595a475a4a564a36492649064b18374637263426371632163a54381438043534276a1)) = box12906_14_gram12_run64 := by decide +kernel

private def box12906_14_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram12_run64.bind (run row12906Orientation.signs 14 0xb064b654b054b483b673654360435062b452b352534250426532b271))).map Grid.toRows)
private def box12906_14_gram12_run96 : Option (Grid 12) := box12906_14_gram12_run96Rows.map Grid.ofRows
private theorem box12906_14_gram12_run96_eq : (box12906_14_gram12_run64.bind (run row12906Orientation.signs 14 0xb064b654b054b483b673654360435062b452b352534250426532b271)) = box12906_14_gram12_run96 := by decide +kernel

private theorem box12906_14_gram12_run : box12906_14_gram10_right.bind (run row12906Orientation.signs 110 0xb064b654b054b483b673654360435062b452b352534250426532b271726163214021849063402140213043204210321053b7b3a5b1a57295ba7595a475a4a564a36492649064b18374637263426371632163a54381438043534276a143619041652163214021849063402130612042103210b397b197a3649364a164906442637163216360435142613276a143619041632140212130612032105164426371632163613276a1436160316321213053206120321061949164216321306120321021639143324061209364426363402140213063804260864032404310) = box12906_14_gram12_run96 :=
  run_from_eq row12906Orientation.signs 32 78 0xb064b654b054b483b673654360435062b452b352534250426532b271726163214021849063402140213043204210321053b7b3a5b1a57295ba7595a475a4a564a36492649064b18374637263426371632163a54381438043534276a143619041652163214021849063402130612042103210b397b197a3649364a164906442637163216360435142613276a143619041632140212130612032105164426371632163613276a1436160316321213053206120321061949164216321306120321021639143324061209364426363402140213063804260864032404310 box12906_14_gram12_run0_eq (run_from_eq row12906Orientation.signs 32 46 0xb064b654b054b483b673654360435062b452b352534250426532b271726163214021849063402140213043204210321053b7b3a5b1a57295ba7595a475a4a564a36492649064b18374637263426371632163a54381438043534276a143619041652163214021849063402130612042103210b397b197a3649364a164906442637163216360435142613276a143619041632140212130612032105164 box12906_14_gram12_run32_eq (run_from_eq row12906Orientation.signs 32 14 0xb064b654b054b483b673654360435062b452b352534250426532b271726163214021849063402140213043204210321053b7b3a5b1a57295ba7595a475a4a564a36492649064b18374637263426371632163a54381438043534276a1 box12906_14_gram12_run64_eq (box12906_14_gram12_run96_eq)))

def box12906_14_gram12 : Tree 12 := .close 110 0xb064b654b054b483b673654360435062b452b352534250426532b271726163214021849063402140213043204210321053b7b3a5b1a57295ba7595a475a4a564a36492649064b18374637263426371632163a54381438043534276a143619041652163214021849063402130612042103210b397b197a3649364a164906442637163216360435142613276a143619041632140212130612032105164426371632163613276a1436160316321213053206120321061949164216321306120321021639143324061209364426363402140213063804260864032404310
private theorem box12906_14_gram12_checked : box12906_14_gram12.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box12906_14_gram12_run (by decide +kernel)

def box12906_14_gram10 : Tree 12 := .split 2 0x63808640 0 4 (65228937977682) box12906_14_gram11 box12906_14_gram12
private theorem box12906_14_gram10_checked : box12906_14_gram10.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box12906_14_gram10_run box12906_14_gram10_left_eq box12906_14_gram10_right_eq box12906_14_gram11_checked box12906_14_gram12_checked

private def box12906_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram9_right.bind (run row12906Orientation.signs 2 0x50626320))).map Grid.toRows)
private def box12906_14_gram13_run0 : Option (Grid 12) := box12906_14_gram13_run0Rows.map Grid.ofRows
private theorem box12906_14_gram13_run0_eq : (box12906_14_gram9_right.bind (run row12906Orientation.signs 2 0x50626320)) = box12906_14_gram13_run0 := by decide +kernel

private theorem box12906_14_gram13_run : box12906_14_gram9_right.bind (run row12906Orientation.signs 2 0x50626320) = box12906_14_gram13_run0 :=
  box12906_14_gram13_run0_eq

private def box12906_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram13_run0 0 0 0 4 (65228937977682) false).map Grid.toRows)
private def box12906_14_gram13_left : Option (Grid 12) := box12906_14_gram13_leftRows.map Grid.ofRows
private theorem box12906_14_gram13_left_eq : splitChild? row12906Orientation.signs box12906_14_gram13_run0 0 0 0 4 (65228937977682) false = box12906_14_gram13_left := by decide +kernel

private def box12906_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram13_run0 0 0 0 4 (65228937977682) true).map Grid.toRows)
private def box12906_14_gram13_right : Option (Grid 12) := box12906_14_gram13_rightRows.map Grid.ofRows
private theorem box12906_14_gram13_right_eq : splitChild? row12906Orientation.signs box12906_14_gram13_run0 0 0 0 4 (65228937977682) true = box12906_14_gram13_right := by decide +kernel

private def box12906_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram13_left.bind (run row12906Orientation.signs 7 0x4320426363403210639421404320))).map Grid.toRows)
private def box12906_14_gram14_run0 : Option (Grid 12) := box12906_14_gram14_run0Rows.map Grid.ofRows
private theorem box12906_14_gram14_run0_eq : (box12906_14_gram13_left.bind (run row12906Orientation.signs 7 0x4320426363403210639421404320)) = box12906_14_gram14_run0 := by decide +kernel

private theorem box12906_14_gram14_run : box12906_14_gram13_left.bind (run row12906Orientation.signs 7 0x4320426363403210639421404320) = box12906_14_gram14_run0 :=
  box12906_14_gram14_run0_eq

def box12906_14_gram14 : Tree 12 := .close 7 0x4320426363403210639421404320
private theorem box12906_14_gram14_checked : box12906_14_gram14.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box12906_14_gram14_run (by decide +kernel)

private def box12906_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram13_right.bind (run row12906Orientation.signs 5 0x63405320639432404310))).map Grid.toRows)
private def box12906_14_gram15_run0 : Option (Grid 12) := box12906_14_gram15_run0Rows.map Grid.ofRows
private theorem box12906_14_gram15_run0_eq : (box12906_14_gram13_right.bind (run row12906Orientation.signs 5 0x63405320639432404310)) = box12906_14_gram15_run0 := by decide +kernel

private theorem box12906_14_gram15_run : box12906_14_gram13_right.bind (run row12906Orientation.signs 5 0x63405320639432404310) = box12906_14_gram15_run0 :=
  box12906_14_gram15_run0_eq

private def box12906_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram15_run0 0 0 0 6 (186760539307031) false).map Grid.toRows)
private def box12906_14_gram15_left : Option (Grid 12) := box12906_14_gram15_leftRows.map Grid.ofRows
private theorem box12906_14_gram15_left_eq : splitChild? row12906Orientation.signs box12906_14_gram15_run0 0 0 0 6 (186760539307031) false = box12906_14_gram15_left := by decide +kernel

private def box12906_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram15_run0 0 0 0 6 (186760539307031) true).map Grid.toRows)
private def box12906_14_gram15_right : Option (Grid 12) := box12906_14_gram15_rightRows.map Grid.ofRows
private theorem box12906_14_gram15_right_eq : splitChild? row12906Orientation.signs box12906_14_gram15_run0 0 0 0 6 (186760539307031) true = box12906_14_gram15_right := by decide +kernel

private def box12906_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram15_left.bind (run row12906Orientation.signs 32 0x2140213032104263214021304320321042632140213043203210426321402130432032104263214032105164426321303210619491642140213091a64263a062634061406130))).map Grid.toRows)
private def box12906_14_gram16_run0 : Option (Grid 12) := box12906_14_gram16_run0Rows.map Grid.ofRows
private theorem box12906_14_gram16_run0_eq : (box12906_14_gram15_left.bind (run row12906Orientation.signs 32 0x2140213032104263214021304320321042632140213043203210426321402130432032104263214032105164426321303210619491642140213091a64263a062634061406130)) = box12906_14_gram16_run0 := by decide +kernel

private def box12906_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram16_run0.bind (run row12906Orientation.signs 3 0x214021303210))).map Grid.toRows)
private def box12906_14_gram16_run32 : Option (Grid 12) := box12906_14_gram16_run32Rows.map Grid.ofRows
private theorem box12906_14_gram16_run32_eq : (box12906_14_gram16_run0.bind (run row12906Orientation.signs 3 0x214021303210)) = box12906_14_gram16_run32 := by decide +kernel

private theorem box12906_14_gram16_run : box12906_14_gram15_left.bind (run row12906Orientation.signs 35 0x2140213032104263214021304320321042632140213043203210426321402130432032104263214032105164426321303210619491642140213091a64263a062634061406130) = box12906_14_gram16_run32 :=
  run_from_eq row12906Orientation.signs 32 3 0x2140213032104263214021304320321042632140213043203210426321402130432032104263214032105164426321303210619491642140213091a64263a062634061406130 box12906_14_gram16_run0_eq (box12906_14_gram16_run32_eq)

private def box12906_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram16_run32 0 0 0 4 (83454225837168) false).map Grid.toRows)
private def box12906_14_gram16_left : Option (Grid 12) := box12906_14_gram16_leftRows.map Grid.ofRows
private theorem box12906_14_gram16_left_eq : splitChild? row12906Orientation.signs box12906_14_gram16_run32 0 0 0 4 (83454225837168) false = box12906_14_gram16_left := by decide +kernel

private def box12906_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram16_run32 0 0 0 4 (83454225837168) true).map Grid.toRows)
private def box12906_14_gram16_right : Option (Grid 12) := box12906_14_gram16_rightRows.map Grid.ofRows
private theorem box12906_14_gram16_right_eq : splitChild? row12906Orientation.signs box12906_14_gram16_run32 0 0 0 4 (83454225837168) true = box12906_14_gram16_right := by decide +kernel

private def box12906_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram16_left.bind (run row12906Orientation.signs 4 0x6432634043204210))).map Grid.toRows)
private def box12906_14_gram17_run0 : Option (Grid 12) := box12906_14_gram17_run0Rows.map Grid.ofRows
private theorem box12906_14_gram17_run0_eq : (box12906_14_gram16_left.bind (run row12906Orientation.signs 4 0x6432634043204210)) = box12906_14_gram17_run0 := by decide +kernel

private theorem box12906_14_gram17_run : box12906_14_gram16_left.bind (run row12906Orientation.signs 4 0x6432634043204210) = box12906_14_gram17_run0 :=
  box12906_14_gram17_run0_eq

def box12906_14_gram17 : Tree 12 := .close 4 0x6432634043204210
private theorem box12906_14_gram17_checked : box12906_14_gram17.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box12906_14_gram17_run (by decide +kernel)

private def box12906_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram16_right.bind (run row12906Orientation.signs 32 0x2064425353a775a4a564653253a775a4a5647463653276a1321053a7a564a54365217590534021306120321070a351425042214021304210a364a064906442639041634032402130431042103210))).map Grid.toRows)
private def box12906_14_gram18_run0 : Option (Grid 12) := box12906_14_gram18_run0Rows.map Grid.ofRows
private theorem box12906_14_gram18_run0_eq : (box12906_14_gram16_right.bind (run row12906Orientation.signs 32 0x2064425353a775a4a564653253a775a4a5647463653276a1321053a7a564a54365217590534021306120321070a351425042214021304210a364a064906442639041634032402130431042103210)) = box12906_14_gram18_run0 := by decide +kernel

private def box12906_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram18_run0.bind (run row12906Orientation.signs 7 0x2064425353a775a4a564653253a7))).map Grid.toRows)
private def box12906_14_gram18_run32 : Option (Grid 12) := box12906_14_gram18_run32Rows.map Grid.ofRows
private theorem box12906_14_gram18_run32_eq : (box12906_14_gram18_run0.bind (run row12906Orientation.signs 7 0x2064425353a775a4a564653253a7)) = box12906_14_gram18_run32 := by decide +kernel

private theorem box12906_14_gram18_run : box12906_14_gram16_right.bind (run row12906Orientation.signs 39 0x2064425353a775a4a564653253a775a4a5647463653276a1321053a7a564a54365217590534021306120321070a351425042214021304210a364a064906442639041634032402130431042103210) = box12906_14_gram18_run32 :=
  run_from_eq row12906Orientation.signs 32 7 0x2064425353a775a4a564653253a775a4a5647463653276a1321053a7a564a54365217590534021306120321070a351425042214021304210a364a064906442639041634032402130431042103210 box12906_14_gram18_run0_eq (box12906_14_gram18_run32_eq)

def box12906_14_gram18 : Tree 12 := .close 39 0x2064425353a775a4a564653253a775a4a5647463653276a1321053a7a564a54365217590534021306120321070a351425042214021304210a364a064906442639041634032402130431042103210
private theorem box12906_14_gram18_checked : box12906_14_gram18.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box12906_14_gram18_run (by decide +kernel)

def box12906_14_gram16 : Tree 12 := .split 35 0x2140213032104263214021304320321042632140213043203210426321402130432032104263214032105164426321303210619491642140213091a64263a062634061406130 0 4 (83454225837168) box12906_14_gram17 box12906_14_gram18
private theorem box12906_14_gram16_checked : box12906_14_gram16.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box12906_14_gram16_run box12906_14_gram16_left_eq box12906_14_gram16_right_eq box12906_14_gram17_checked box12906_14_gram18_checked

private def box12906_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram15_right.bind (run row12906Orientation.signs 9 0x2130a263324042102130a364536442636320))).map Grid.toRows)
private def box12906_14_gram19_run0 : Option (Grid 12) := box12906_14_gram19_run0Rows.map Grid.ofRows
private theorem box12906_14_gram19_run0_eq : (box12906_14_gram15_right.bind (run row12906Orientation.signs 9 0x2130a263324042102130a364536442636320)) = box12906_14_gram19_run0 := by decide +kernel

private theorem box12906_14_gram19_run : box12906_14_gram15_right.bind (run row12906Orientation.signs 9 0x2130a263324042102130a364536442636320) = box12906_14_gram19_run0 :=
  box12906_14_gram19_run0_eq

private def box12906_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram19_run0 0 0 0 4 (83454225837168) false).map Grid.toRows)
private def box12906_14_gram19_left : Option (Grid 12) := box12906_14_gram19_leftRows.map Grid.ofRows
private theorem box12906_14_gram19_left_eq : splitChild? row12906Orientation.signs box12906_14_gram19_run0 0 0 0 4 (83454225837168) false = box12906_14_gram19_left := by decide +kernel

private def box12906_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram19_run0 0 0 0 4 (83454225837168) true).map Grid.toRows)
private def box12906_14_gram19_right : Option (Grid 12) := box12906_14_gram19_rightRows.map Grid.ofRows
private theorem box12906_14_gram19_right_eq : splitChild? row12906Orientation.signs box12906_14_gram19_run0 0 0 0 4 (83454225837168) true = box12906_14_gram19_right := by decide +kernel

private def box12906_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram19_left.bind (run row12906Orientation.signs 14 0x40314320321042636340214021304320426360326340324043104210))).map Grid.toRows)
private def box12906_14_gram20_run0 : Option (Grid 12) := box12906_14_gram20_run0Rows.map Grid.ofRows
private theorem box12906_14_gram20_run0_eq : (box12906_14_gram19_left.bind (run row12906Orientation.signs 14 0x40314320321042636340214021304320426360326340324043104210)) = box12906_14_gram20_run0 := by decide +kernel

private theorem box12906_14_gram20_run : box12906_14_gram19_left.bind (run row12906Orientation.signs 14 0x40314320321042636340214021304320426360326340324043104210) = box12906_14_gram20_run0 :=
  box12906_14_gram20_run0_eq

def box12906_14_gram20 : Tree 12 := .close 14 0x40314320321042636340214021304320426360326340324043104210
private theorem box12906_14_gram20_checked : box12906_14_gram20.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box12906_14_gram20_run (by decide +kernel)

private def box12906_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram19_right.bind (run row12906Orientation.signs 22 0x3240421050626532213053403240421070a32130a394a364a0649064426391439043a0626340324043104210))).map Grid.toRows)
private def box12906_14_gram21_run0 : Option (Grid 12) := box12906_14_gram21_run0Rows.map Grid.ofRows
private theorem box12906_14_gram21_run0_eq : (box12906_14_gram19_right.bind (run row12906Orientation.signs 22 0x3240421050626532213053403240421070a32130a394a364a0649064426391439043a0626340324043104210)) = box12906_14_gram21_run0 := by decide +kernel

private theorem box12906_14_gram21_run : box12906_14_gram19_right.bind (run row12906Orientation.signs 22 0x3240421050626532213053403240421070a32130a394a364a0649064426391439043a0626340324043104210) = box12906_14_gram21_run0 :=
  box12906_14_gram21_run0_eq

private def box12906_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram21_run0 0 0 0 6 (198044980524768) false).map Grid.toRows)
private def box12906_14_gram21_left : Option (Grid 12) := box12906_14_gram21_leftRows.map Grid.ofRows
private theorem box12906_14_gram21_left_eq : splitChild? row12906Orientation.signs box12906_14_gram21_run0 0 0 0 6 (198044980524768) false = box12906_14_gram21_left := by decide +kernel

private def box12906_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram21_run0 0 0 0 6 (198044980524768) true).map Grid.toRows)
private def box12906_14_gram21_right : Option (Grid 12) := box12906_14_gram21_rightRows.map Grid.ofRows
private theorem box12906_14_gram21_right_eq : splitChild? row12906Orientation.signs box12906_14_gram21_run0 0 0 0 6 (198044980524768) true = box12906_14_gram21_right := by decide +kernel

private def box12906_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram21_left.bind (run row12906Orientation.signs 23 0x2064425353a775a4a5647463653276a1324053a775a4a194a564916474634263a543653276a153406130a3646340))).map Grid.toRows)
private def box12906_14_gram22_run0 : Option (Grid 12) := box12906_14_gram22_run0Rows.map Grid.ofRows
private theorem box12906_14_gram22_run0_eq : (box12906_14_gram21_left.bind (run row12906Orientation.signs 23 0x2064425353a775a4a5647463653276a1324053a775a4a194a564916474634263a543653276a153406130a3646340)) = box12906_14_gram22_run0 := by decide +kernel

private theorem box12906_14_gram22_run : box12906_14_gram21_left.bind (run row12906Orientation.signs 23 0x2064425353a775a4a5647463653276a1324053a775a4a194a564916474634263a543653276a153406130a3646340) = box12906_14_gram22_run0 :=
  box12906_14_gram22_run0_eq

def box12906_14_gram22 : Tree 12 := .close 23 0x2064425353a775a4a5647463653276a1324053a775a4a194a564916474634263a543653276a153406130a3646340
private theorem box12906_14_gram22_checked : box12906_14_gram22.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box12906_14_gram22_run (by decide +kernel)

private def box12906_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram21_right.bind (run row12906Orientation.signs 32 0x206565a4a56420644253a543504343a2a372654253425042324042a953a792a6a296729595a475a4a564926474634253653272a153403240214053a792a6a296769595a475a4a564926492534253506265325340324053a7a5644253506265327590534053a792a695a475a4a56470a374635062653276a1a2605340324042105397a1949564a36493649164a06490644263a5435062653275905340613021306320))).map Grid.toRows)
private def box12906_14_gram23_run0 : Option (Grid 12) := box12906_14_gram23_run0Rows.map Grid.ofRows
private theorem box12906_14_gram23_run0_eq : (box12906_14_gram21_right.bind (run row12906Orientation.signs 32 0x206565a4a56420644253a543504343a2a372654253425042324042a953a792a6a296729595a475a4a564926474634253653272a153403240214053a792a6a296769595a475a4a564926492534253506265325340324053a7a5644253506265327590534053a792a695a475a4a56470a374635062653276a1a2605340324042105397a1949564a36493649164a06490644263a5435062653275905340613021306320)) = box12906_14_gram23_run0 := by decide +kernel

private def box12906_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram23_run0.bind (run row12906Orientation.signs 32 0x206565a4a56420644253a543504343a2a372654253425042324042a953a792a6a296729595a475a4a564926474634253653272a153403240214053a792a6a296769595a475a4a564926492534253506265325340324053a7a5644253506265327590))).map Grid.toRows)
private def box12906_14_gram23_run32 : Option (Grid 12) := box12906_14_gram23_run32Rows.map Grid.ofRows
private theorem box12906_14_gram23_run32_eq : (box12906_14_gram23_run0.bind (run row12906Orientation.signs 32 0x206565a4a56420644253a543504343a2a372654253425042324042a953a792a6a296729595a475a4a564926474634253653272a153403240214053a792a6a296769595a475a4a564926492534253506265325340324053a7a5644253506265327590)) = box12906_14_gram23_run32 := by decide +kernel

private def box12906_14_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram23_run32.bind (run row12906Orientation.signs 17 0x206565a4a56420644253a543504343a2a372654253425042324042a953a792a6a296))).map Grid.toRows)
private def box12906_14_gram23_run64 : Option (Grid 12) := box12906_14_gram23_run64Rows.map Grid.ofRows
private theorem box12906_14_gram23_run64_eq : (box12906_14_gram23_run32.bind (run row12906Orientation.signs 17 0x206565a4a56420644253a543504343a2a372654253425042324042a953a792a6a296)) = box12906_14_gram23_run64 := by decide +kernel

private theorem box12906_14_gram23_run : box12906_14_gram21_right.bind (run row12906Orientation.signs 81 0x206565a4a56420644253a543504343a2a372654253425042324042a953a792a6a296729595a475a4a564926474634253653272a153403240214053a792a6a296769595a475a4a564926492534253506265325340324053a7a5644253506265327590534053a792a695a475a4a56470a374635062653276a1a2605340324042105397a1949564a36493649164a06490644263a5435062653275905340613021306320) = box12906_14_gram23_run64 :=
  run_from_eq row12906Orientation.signs 32 49 0x206565a4a56420644253a543504343a2a372654253425042324042a953a792a6a296729595a475a4a564926474634253653272a153403240214053a792a6a296769595a475a4a564926492534253506265325340324053a7a5644253506265327590534053a792a695a475a4a56470a374635062653276a1a2605340324042105397a1949564a36493649164a06490644263a5435062653275905340613021306320 box12906_14_gram23_run0_eq (run_from_eq row12906Orientation.signs 32 17 0x206565a4a56420644253a543504343a2a372654253425042324042a953a792a6a296729595a475a4a564926474634253653272a153403240214053a792a6a296769595a475a4a564926492534253506265325340324053a7a5644253506265327590 box12906_14_gram23_run32_eq (box12906_14_gram23_run64_eq))

def box12906_14_gram23 : Tree 12 := .close 81 0x206565a4a56420644253a543504343a2a372654253425042324042a953a792a6a296729595a475a4a564926474634253653272a153403240214053a792a6a296769595a475a4a564926492534253506265325340324053a7a5644253506265327590534053a792a695a475a4a56470a374635062653276a1a2605340324042105397a1949564a36493649164a06490644263a5435062653275905340613021306320
private theorem box12906_14_gram23_checked : box12906_14_gram23.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box12906_14_gram23_run (by decide +kernel)

def box12906_14_gram21 : Tree 12 := .split 22 0x3240421050626532213053403240421070a32130a394a364a0649064426391439043a0626340324043104210 0 6 (198044980524768) box12906_14_gram22 box12906_14_gram23
private theorem box12906_14_gram21_checked : box12906_14_gram21.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box12906_14_gram21_run box12906_14_gram21_left_eq box12906_14_gram21_right_eq box12906_14_gram22_checked box12906_14_gram23_checked

def box12906_14_gram19 : Tree 12 := .split 9 0x2130a263324042102130a364536442636320 0 4 (83454225837168) box12906_14_gram20 box12906_14_gram21
private theorem box12906_14_gram19_checked : box12906_14_gram19.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box12906_14_gram19_run box12906_14_gram19_left_eq box12906_14_gram19_right_eq box12906_14_gram20_checked box12906_14_gram21_checked

def box12906_14_gram15 : Tree 12 := .split 5 0x63405320639432404310 0 6 (186760539307031) box12906_14_gram16 box12906_14_gram19
private theorem box12906_14_gram15_checked : box12906_14_gram15.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box12906_14_gram15_run box12906_14_gram15_left_eq box12906_14_gram15_right_eq box12906_14_gram16_checked box12906_14_gram19_checked

def box12906_14_gram13 : Tree 12 := .split 2 0x50626320 0 4 (65228937977682) box12906_14_gram14 box12906_14_gram15
private theorem box12906_14_gram13_checked : box12906_14_gram13.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box12906_14_gram13_run box12906_14_gram13_left_eq box12906_14_gram13_right_eq box12906_14_gram14_checked box12906_14_gram15_checked

def box12906_14_gram9 : Tree 12 := .split 0 0x0 0 6 (164191656871557) box12906_14_gram10 box12906_14_gram13
private theorem box12906_14_gram9_checked : box12906_14_gram9.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box12906_14_gram9_run box12906_14_gram9_left_eq box12906_14_gram9_right_eq box12906_14_gram10_checked box12906_14_gram13_checked

private def box12906_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram8_right.bind (run row12906Orientation.signs 32 0xa3946194a09490644263654340319340634053403240213043104210506290414031324091402130431042104031324021304310421063946094906442635362904140319340634032402130431042106394609442639043904140319340634032402130431042109041403132402130431063949143934140313240431040314310a04140314310))).map Grid.toRows)
private def box12906_14_gram24_run0 : Option (Grid 12) := box12906_14_gram24_run0Rows.map Grid.ofRows
private theorem box12906_14_gram24_run0_eq : (box12906_14_gram8_right.bind (run row12906Orientation.signs 32 0xa3946194a09490644263654340319340634053403240213043104210506290414031324091402130431042104031324021304310421063946094906442635362904140319340634032402130431042106394609442639043904140319340634032402130431042109041403132402130431063949143934140313240431040314310a04140314310)) = box12906_14_gram24_run0 := by decide +kernel

private def box12906_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram24_run0.bind (run row12906Orientation.signs 32 0xa3946194a094906442636543403193406340534032402130431042105062904140313240914021304310421040313240213043104210639460949064426353629041403193406340))).map Grid.toRows)
private def box12906_14_gram24_run32 : Option (Grid 12) := box12906_14_gram24_run32Rows.map Grid.ofRows
private theorem box12906_14_gram24_run32_eq : (box12906_14_gram24_run0.bind (run row12906Orientation.signs 32 0xa3946194a094906442636543403193406340534032402130431042105062904140313240914021304310421040313240213043104210639460949064426353629041403193406340)) = box12906_14_gram24_run32 := by decide +kernel

private def box12906_14_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram24_run32.bind (run row12906Orientation.signs 4 0xa3946194a0949064))).map Grid.toRows)
private def box12906_14_gram24_run64 : Option (Grid 12) := box12906_14_gram24_run64Rows.map Grid.ofRows
private theorem box12906_14_gram24_run64_eq : (box12906_14_gram24_run32.bind (run row12906Orientation.signs 4 0xa3946194a0949064)) = box12906_14_gram24_run64 := by decide +kernel

private theorem box12906_14_gram24_run : box12906_14_gram8_right.bind (run row12906Orientation.signs 68 0xa3946194a09490644263654340319340634053403240213043104210506290414031324091402130431042104031324021304310421063946094906442635362904140319340634032402130431042106394609442639043904140319340634032402130431042109041403132402130431063949143934140313240431040314310a04140314310) = box12906_14_gram24_run64 :=
  run_from_eq row12906Orientation.signs 32 36 0xa3946194a09490644263654340319340634053403240213043104210506290414031324091402130431042104031324021304310421063946094906442635362904140319340634032402130431042106394609442639043904140319340634032402130431042109041403132402130431063949143934140313240431040314310a04140314310 box12906_14_gram24_run0_eq (run_from_eq row12906Orientation.signs 32 4 0xa3946194a094906442636543403193406340534032402130431042105062904140313240914021304310421040313240213043104210639460949064426353629041403193406340 box12906_14_gram24_run32_eq (box12906_14_gram24_run64_eq))

private def box12906_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram24_run64 0 0 0 6 (168459440662616) false).map Grid.toRows)
private def box12906_14_gram24_left : Option (Grid 12) := box12906_14_gram24_leftRows.map Grid.ofRows
private theorem box12906_14_gram24_left_eq : splitChild? row12906Orientation.signs box12906_14_gram24_run64 0 0 0 6 (168459440662616) false = box12906_14_gram24_left := by decide +kernel

private def box12906_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_14_gram24_run64 0 0 0 6 (168459440662616) true).map Grid.toRows)
private def box12906_14_gram24_right : Option (Grid 12) := box12906_14_gram24_rightRows.map Grid.ofRows
private theorem box12906_14_gram24_right_eq : splitChild? row12906Orientation.signs box12906_14_gram24_run64 0 0 0 6 (168459440662616) true = box12906_14_gram24_right := by decide +kernel

private def box12906_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram24_left.bind (run row12906Orientation.signs 32 0xa08787b5709597a495a485a475a4a56470a37463a543654380435342504276a187a0a8908490324061406320a094a364a164906470a342637163804376a16041849063406140))).map Grid.toRows)
private def box12906_14_gram25_run0 : Option (Grid 12) := box12906_14_gram25_run0Rows.map Grid.ofRows
private theorem box12906_14_gram25_run0_eq : (box12906_14_gram24_left.bind (run row12906Orientation.signs 32 0xa08787b5709597a495a485a475a4a56470a37463a543654380435342504276a187a0a8908490324061406320a094a364a164906470a342637163804376a16041849063406140)) = box12906_14_gram25_run0 := by decide +kernel

private def box12906_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram25_run0.bind (run row12906Orientation.signs 3 0xa08787b57095))).map Grid.toRows)
private def box12906_14_gram25_run32 : Option (Grid 12) := box12906_14_gram25_run32Rows.map Grid.ofRows
private theorem box12906_14_gram25_run32_eq : (box12906_14_gram25_run0.bind (run row12906Orientation.signs 3 0xa08787b57095)) = box12906_14_gram25_run32 := by decide +kernel

private theorem box12906_14_gram25_run : box12906_14_gram24_left.bind (run row12906Orientation.signs 35 0xa08787b5709597a495a485a475a4a56470a37463a543654380435342504276a187a0a8908490324061406320a094a364a164906470a342637163804376a16041849063406140) = box12906_14_gram25_run32 :=
  run_from_eq row12906Orientation.signs 32 3 0xa08787b5709597a495a485a475a4a56470a37463a543654380435342504276a187a0a8908490324061406320a094a364a164906470a342637163804376a16041849063406140 box12906_14_gram25_run0_eq (box12906_14_gram25_run32_eq)

def box12906_14_gram25 : Tree 12 := .close 35 0xa08787b5709597a495a485a475a4a56470a37463a543654380435342504276a187a0a8908490324061406320a094a364a164906470a342637163804376a16041849063406140
private theorem box12906_14_gram25_checked : box12906_14_gram25.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box12906_14_gram25_run (by decide +kernel)

private def box12906_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram24_right.bind (run row12906Orientation.signs 32 0x20644253324042a953a792a6a29675a4a394a564936492647463426342539243634265325340324053a792a6a296a394a564936442634253924350626342653275905340324053a792a6a29695a4a564425392435062653275905340324053a792a695a4a56470a3425350626532a26175905340324021402130421053a795a4a394a194a5649364916470a35062653276a17590634053403240614021304310421053a795a4a394a564936470a34263506265324031759063405340324021304310421053a795a4a394a5649364a064906470a34263a5435062653240317590634053403240213043104210a39493645364a064906470a3426350624031634032402130632043104210))).map Grid.toRows)
private def box12906_14_gram26_run0 : Option (Grid 12) := box12906_14_gram26_run0Rows.map Grid.ofRows
private theorem box12906_14_gram26_run0_eq : (box12906_14_gram24_right.bind (run row12906Orientation.signs 32 0x20644253324042a953a792a6a29675a4a394a564936492647463426342539243634265325340324053a792a6a296a394a564936442634253924350626342653275905340324053a792a6a29695a4a564425392435062653275905340324053a792a695a4a56470a3425350626532a26175905340324021402130421053a795a4a394a194a5649364916470a35062653276a17590634053403240614021304310421053a795a4a394a564936470a34263506265324031759063405340324021304310421053a795a4a394a5649364a064906470a34263a5435062653240317590634053403240213043104210a39493645364a064906470a3426350624031634032402130632043104210)) = box12906_14_gram26_run0 := by decide +kernel

private def box12906_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram26_run0.bind (run row12906Orientation.signs 32 0x20644253324042a953a792a6a29675a4a394a564936492647463426342539243634265325340324053a792a6a296a394a564936442634253924350626342653275905340324053a792a6a29695a4a564425392435062653275905340324053a792a695a4a56470a3425350626532a26175905340324021402130421053a795a4a394a194a5649364916470a35062653276a17590634053403240614021304310421053a795a4a394a564936470a34263506265324031759063405340324021304310421053a795a4a394))).map Grid.toRows)
private def box12906_14_gram26_run32 : Option (Grid 12) := box12906_14_gram26_run32Rows.map Grid.ofRows
private theorem box12906_14_gram26_run32_eq : (box12906_14_gram26_run0.bind (run row12906Orientation.signs 32 0x20644253324042a953a792a6a29675a4a394a564936492647463426342539243634265325340324053a792a6a296a394a564936442634253924350626342653275905340324053a792a6a29695a4a564425392435062653275905340324053a792a695a4a56470a3425350626532a26175905340324021402130421053a795a4a394a194a5649364916470a35062653276a17590634053403240614021304310421053a795a4a394a564936470a34263506265324031759063405340324021304310421053a795a4a394)) = box12906_14_gram26_run32 := by decide +kernel

private def box12906_14_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram26_run32.bind (run row12906Orientation.signs 32 0x20644253324042a953a792a6a29675a4a394a564936492647463426342539243634265325340324053a792a6a296a394a564936442634253924350626342653275905340324053a792a6a29695a4a564425392435062653275905340324053a792a695a4a56470a3425350626532a26175905340324021402130421053a795a4a394a194a56493649164))).map Grid.toRows)
private def box12906_14_gram26_run64 : Option (Grid 12) := box12906_14_gram26_run64Rows.map Grid.ofRows
private theorem box12906_14_gram26_run64_eq : (box12906_14_gram26_run32.bind (run row12906Orientation.signs 32 0x20644253324042a953a792a6a29675a4a394a564936492647463426342539243634265325340324053a792a6a296a394a564936442634253924350626342653275905340324053a792a6a29695a4a564425392435062653275905340324053a792a695a4a56470a3425350626532a26175905340324021402130421053a795a4a394a194a56493649164)) = box12906_14_gram26_run64 := by decide +kernel

private def box12906_14_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram26_run64.bind (run row12906Orientation.signs 32 0x20644253324042a953a792a6a29675a4a394a564936492647463426342539243634265325340324053a792a6a296a394a564936442634253924350626342653275905340324053a792a6))).map Grid.toRows)
private def box12906_14_gram26_run96 : Option (Grid 12) := box12906_14_gram26_run96Rows.map Grid.ofRows
private theorem box12906_14_gram26_run96_eq : (box12906_14_gram26_run64.bind (run row12906Orientation.signs 32 0x20644253324042a953a792a6a29675a4a394a564936492647463426342539243634265325340324053a792a6a296a394a564936442634253924350626342653275905340324053a792a6)) = box12906_14_gram26_run96 := by decide +kernel

private def box12906_14_gram26_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_14_gram26_run96.bind (run row12906Orientation.signs 5 0x20644253324042a953a7))).map Grid.toRows)
private def box12906_14_gram26_run128 : Option (Grid 12) := box12906_14_gram26_run128Rows.map Grid.ofRows
private theorem box12906_14_gram26_run128_eq : (box12906_14_gram26_run96.bind (run row12906Orientation.signs 5 0x20644253324042a953a7)) = box12906_14_gram26_run128 := by decide +kernel

private theorem box12906_14_gram26_run : box12906_14_gram24_right.bind (run row12906Orientation.signs 133 0x20644253324042a953a792a6a29675a4a394a564936492647463426342539243634265325340324053a792a6a296a394a564936442634253924350626342653275905340324053a792a6a29695a4a564425392435062653275905340324053a792a695a4a56470a3425350626532a26175905340324021402130421053a795a4a394a194a5649364916470a35062653276a17590634053403240614021304310421053a795a4a394a564936470a34263506265324031759063405340324021304310421053a795a4a394a5649364a064906470a34263a5435062653240317590634053403240213043104210a39493645364a064906470a3426350624031634032402130632043104210) = box12906_14_gram26_run128 :=
  run_from_eq row12906Orientation.signs 32 101 0x20644253324042a953a792a6a29675a4a394a564936492647463426342539243634265325340324053a792a6a296a394a564936442634253924350626342653275905340324053a792a6a29695a4a564425392435062653275905340324053a792a695a4a56470a3425350626532a26175905340324021402130421053a795a4a394a194a5649364916470a35062653276a17590634053403240614021304310421053a795a4a394a564936470a34263506265324031759063405340324021304310421053a795a4a394a5649364a064906470a34263a5435062653240317590634053403240213043104210a39493645364a064906470a3426350624031634032402130632043104210 box12906_14_gram26_run0_eq (run_from_eq row12906Orientation.signs 32 69 0x20644253324042a953a792a6a29675a4a394a564936492647463426342539243634265325340324053a792a6a296a394a564936442634253924350626342653275905340324053a792a6a29695a4a564425392435062653275905340324053a792a695a4a56470a3425350626532a26175905340324021402130421053a795a4a394a194a5649364916470a35062653276a17590634053403240614021304310421053a795a4a394a564936470a34263506265324031759063405340324021304310421053a795a4a394 box12906_14_gram26_run32_eq (run_from_eq row12906Orientation.signs 32 37 0x20644253324042a953a792a6a29675a4a394a564936492647463426342539243634265325340324053a792a6a296a394a564936442634253924350626342653275905340324053a792a6a29695a4a564425392435062653275905340324053a792a695a4a56470a3425350626532a26175905340324021402130421053a795a4a394a194a56493649164 box12906_14_gram26_run64_eq (run_from_eq row12906Orientation.signs 32 5 0x20644253324042a953a792a6a29675a4a394a564936492647463426342539243634265325340324053a792a6a296a394a564936442634253924350626342653275905340324053a792a6 box12906_14_gram26_run96_eq (box12906_14_gram26_run128_eq))))

def box12906_14_gram26 : Tree 12 := .close 133 0x20644253324042a953a792a6a29675a4a394a564936492647463426342539243634265325340324053a792a6a296a394a564936442634253924350626342653275905340324053a792a6a29695a4a564425392435062653275905340324053a792a695a4a56470a3425350626532a26175905340324021402130421053a795a4a394a194a5649364916470a35062653276a17590634053403240614021304310421053a795a4a394a564936470a34263506265324031759063405340324021304310421053a795a4a394a5649364a064906470a34263a5435062653240317590634053403240213043104210a39493645364a064906470a3426350624031634032402130632043104210
private theorem box12906_14_gram26_checked : box12906_14_gram26.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box12906_14_gram26_run (by decide +kernel)

def box12906_14_gram24 : Tree 12 := .split 68 0xa3946194a09490644263654340319340634053403240213043104210506290414031324091402130431042104031324021304310421063946094906442635362904140319340634032402130431042106394609442639043904140319340634032402130431042109041403132402130431063949143934140313240431040314310a04140314310 0 6 (168459440662616) box12906_14_gram25 box12906_14_gram26
private theorem box12906_14_gram24_checked : box12906_14_gram24.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box12906_14_gram24_run box12906_14_gram24_left_eq box12906_14_gram24_right_eq box12906_14_gram25_checked box12906_14_gram26_checked

def box12906_14_gram8 : Tree 12 := .split 1 0x6320 0 4 (101679513696655) box12906_14_gram9 box12906_14_gram24
private theorem box12906_14_gram8_checked : box12906_14_gram8.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box12906_14_gram8_run box12906_14_gram8_left_eq box12906_14_gram8_right_eq box12906_14_gram9_checked box12906_14_gram24_checked

def box12906_14_gram0 : Tree 12 := .split 10 0x42a992a6a29665922130321092a62130321061a4 0 6 (119053892000608) box12906_14_gram1 box12906_14_gram8
private theorem box12906_14_gram0_checked : box12906_14_gram0.checkToFrom row12906Orientation.signs (fun _ => false) box12906_14_start = true :=
  Tree.checkToFrom_split_eq box12906_14_gram0_run box12906_14_gram0_left_eq box12906_14_gram0_right_eq box12906_14_gram1_checked box12906_14_gram8_checked

def box12906_14 : CoherenceTree 12 := .box box12906_14_gram0

theorem box12906_14_checked : box12906_14.withAngles row12906Pattern row12906Orientation.signs row12906Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12906Pattern) (s := row12906Orientation.signs) (cuts := row12906Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12906_14_gram0)
    box12906_14_start_eq box12906_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
