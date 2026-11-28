module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5091 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5091_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5091Pattern row5091Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box5091_9_start : Option (Grid 12) := box5091_9_startRows.map Grid.ofRows
private theorem box5091_9_start_eq : (some (angleStart row5091Pattern row5091Cuts (207112806300908, 207482242207841))) = box5091_9_start := by decide +kernel

private def box5091_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_start.bind (run row5091Orientation.signs 8 0x32614031213032103261213032103261213065b2438132612130b5a95163))).map Grid.toRows)
private def box5091_9_gram0_run0 : Option (Grid 12) := box5091_9_gram0_run0Rows.map Grid.ofRows
private theorem box5091_9_gram0_run0_eq : (box5091_9_start.bind (run row5091Orientation.signs 8 0x32614031213032103261213032103261213065b2438132612130b5a95163)) = box5091_9_gram0_run0 := by decide +kernel

private def box5091_9_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram0_run0.bind (run row5091Orientation.signs 7 0x3261403121303210326121303210))).map Grid.toRows)
private def box5091_9_gram0_run8 : Option (Grid 12) := box5091_9_gram0_run8Rows.map Grid.ofRows
private theorem box5091_9_gram0_run8_eq : (box5091_9_gram0_run0.bind (run row5091Orientation.signs 7 0x3261403121303210326121303210)) = box5091_9_gram0_run8 := by decide +kernel

private theorem box5091_9_gram0_run : box5091_9_start.bind (run row5091Orientation.signs 15 0x32614031213032103261213032103261213065b2438132612130b5a95163) = box5091_9_gram0_run8 :=
  run_from_eq row5091Orientation.signs 8 7 0x32614031213032103261213032103261213065b2438132612130b5a95163 box5091_9_gram0_run0_eq (box5091_9_gram0_run8_eq)

private def box5091_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_9_gram0_run8 0 0 6 7 (116096315184685) false).map Grid.toRows)
private def box5091_9_gram0_left : Option (Grid 12) := box5091_9_gram0_leftRows.map Grid.ofRows
private theorem box5091_9_gram0_left_eq : splitChild? row5091Orientation.signs box5091_9_gram0_run8 0 0 6 7 (116096315184685) false = box5091_9_gram0_left := by decide +kernel

private def box5091_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_9_gram0_run8 0 0 6 7 (116096315184685) true).map Grid.toRows)
private def box5091_9_gram0_right : Option (Grid 12) := box5091_9_gram0_rightRows.map Grid.ofRows
private theorem box5091_9_gram0_right_eq : splitChild? row5091Orientation.signs box5091_9_gram0_run8 0 0 6 7 (116096315184685) true = box5091_9_gram0_right := by decide +kernel

private def box5091_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram0_left.bind (run row5091Orientation.signs 4 0x6032321021303210))).map Grid.toRows)
private def box5091_9_gram1_run0 : Option (Grid 12) := box5091_9_gram1_run0Rows.map Grid.ofRows
private theorem box5091_9_gram1_run0_eq : (box5091_9_gram0_left.bind (run row5091Orientation.signs 4 0x6032321021303210)) = box5091_9_gram1_run0 := by decide +kernel

private theorem box5091_9_gram1_run : box5091_9_gram0_left.bind (run row5091Orientation.signs 4 0x6032321021303210) = box5091_9_gram1_run0 :=
  box5091_9_gram1_run0_eq

private def box5091_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_9_gram1_run0 0 0 5 6 (104440445573127) false).map Grid.toRows)
private def box5091_9_gram1_left : Option (Grid 12) := box5091_9_gram1_leftRows.map Grid.ofRows
private theorem box5091_9_gram1_left_eq : splitChild? row5091Orientation.signs box5091_9_gram1_run0 0 0 5 6 (104440445573127) false = box5091_9_gram1_left := by decide +kernel

private def box5091_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_9_gram1_run0 0 0 5 6 (104440445573127) true).map Grid.toRows)
private def box5091_9_gram1_right : Option (Grid 12) := box5091_9_gram1_rightRows.map Grid.ofRows
private theorem box5091_9_gram1_right_eq : splitChild? row5091Orientation.signs box5091_9_gram1_run0 0 0 5 6 (104440445573127) true = box5091_9_gram1_right := by decide +kernel

private theorem box5091_9_gram2_run : box5091_9_gram1_left.bind (run row5091Orientation.signs 0 0x0) = box5091_9_gram1_left :=
  run_from_zero row5091Orientation.signs 0 box5091_9_gram1_left

private def box5091_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_9_gram1_left 0 0 6 7 (71835605568390) false).map Grid.toRows)
private def box5091_9_gram2_left : Option (Grid 12) := box5091_9_gram2_leftRows.map Grid.ofRows
private theorem box5091_9_gram2_left_eq : splitChild? row5091Orientation.signs box5091_9_gram1_left 0 0 6 7 (71835605568390) false = box5091_9_gram2_left := by decide +kernel

private def box5091_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_9_gram1_left 0 0 6 7 (71835605568390) true).map Grid.toRows)
private def box5091_9_gram2_right : Option (Grid 12) := box5091_9_gram2_rightRows.map Grid.ofRows
private theorem box5091_9_gram2_right_eq : splitChild? row5091Orientation.signs box5091_9_gram1_left 0 0 6 7 (71835605568390) true = box5091_9_gram2_right := by decide +kernel

private def box5091_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram2_left.bind (run row5091Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5091_9_gram3_run0 : Option (Grid 12) := box5091_9_gram3_run0Rows.map Grid.ofRows
private theorem box5091_9_gram3_run0_eq : (box5091_9_gram2_left.bind (run row5091Orientation.signs 2 0x20636072)) = box5091_9_gram3_run0 := by decide +kernel

private theorem box5091_9_gram3_run : box5091_9_gram2_left.bind (run row5091Orientation.signs 2 0x20636072) = box5091_9_gram3_run0 :=
  box5091_9_gram3_run0_eq

def box5091_9_gram3 : Tree 12 := .close 2 0x20636072
private theorem box5091_9_gram3_checked : box5091_9_gram3.checkToFrom row5091Orientation.signs (fun _ => false) box5091_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box5091_9_gram3_run (by decide +kernel)

private def box5091_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram2_right.bind (run row5091Orientation.signs 7 0x603242103210213032b7a387b376))).map Grid.toRows)
private def box5091_9_gram4_run0 : Option (Grid 12) := box5091_9_gram4_run0Rows.map Grid.ofRows
private theorem box5091_9_gram4_run0_eq : (box5091_9_gram2_right.bind (run row5091Orientation.signs 7 0x603242103210213032b7a387b376)) = box5091_9_gram4_run0 := by decide +kernel

private theorem box5091_9_gram4_run : box5091_9_gram2_right.bind (run row5091Orientation.signs 7 0x603242103210213032b7a387b376) = box5091_9_gram4_run0 :=
  box5091_9_gram4_run0_eq

private def box5091_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_9_gram4_run0 0 0 5 6 (63878926217520) false).map Grid.toRows)
private def box5091_9_gram4_left : Option (Grid 12) := box5091_9_gram4_leftRows.map Grid.ofRows
private theorem box5091_9_gram4_left_eq : splitChild? row5091Orientation.signs box5091_9_gram4_run0 0 0 5 6 (63878926217520) false = box5091_9_gram4_left := by decide +kernel

private def box5091_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_9_gram4_run0 0 0 5 6 (63878926217520) true).map Grid.toRows)
private def box5091_9_gram4_right : Option (Grid 12) := box5091_9_gram4_rightRows.map Grid.ofRows
private theorem box5091_9_gram4_right_eq : splitChild? row5091Orientation.signs box5091_9_gram4_run0 0 0 5 6 (63878926217520) true = box5091_9_gram4_right := by decide +kernel

private theorem box5091_9_gram5_run : box5091_9_gram4_left.bind (run row5091Orientation.signs 0 0x0) = box5091_9_gram4_left :=
  run_from_zero row5091Orientation.signs 0 box5091_9_gram4_left

private def box5091_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_9_gram4_left 0 0 6 7 (93965960376537) false).map Grid.toRows)
private def box5091_9_gram5_left : Option (Grid 12) := box5091_9_gram5_leftRows.map Grid.ofRows
private theorem box5091_9_gram5_left_eq : splitChild? row5091Orientation.signs box5091_9_gram4_left 0 0 6 7 (93965960376537) false = box5091_9_gram5_left := by decide +kernel

private def box5091_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_9_gram4_left 0 0 6 7 (93965960376537) true).map Grid.toRows)
private def box5091_9_gram5_right : Option (Grid 12) := box5091_9_gram5_rightRows.map Grid.ofRows
private theorem box5091_9_gram5_right_eq : splitChild? row5091Orientation.signs box5091_9_gram4_left 0 0 6 7 (93965960376537) true = box5091_9_gram5_right := by decide +kernel

private def box5091_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram5_left.bind (run row5091Orientation.signs 8 0x32103276217371626130213032b7b3766072))).map Grid.toRows)
private def box5091_9_gram6_run0 : Option (Grid 12) := box5091_9_gram6_run0Rows.map Grid.ofRows
private theorem box5091_9_gram6_run0_eq : (box5091_9_gram5_left.bind (run row5091Orientation.signs 8 0x32103276217371626130213032b7b3766072)) = box5091_9_gram6_run0 := by decide +kernel

private def box5091_9_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram6_run0.bind (run row5091Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5091_9_gram6_run8 : Option (Grid 12) := box5091_9_gram6_run8Rows.map Grid.ofRows
private theorem box5091_9_gram6_run8_eq : (box5091_9_gram6_run0.bind (run row5091Orientation.signs 1 0x3210)) = box5091_9_gram6_run8 := by decide +kernel

private theorem box5091_9_gram6_run : box5091_9_gram5_left.bind (run row5091Orientation.signs 9 0x32103276217371626130213032b7b3766072) = box5091_9_gram6_run8 :=
  run_from_eq row5091Orientation.signs 8 1 0x32103276217371626130213032b7b3766072 box5091_9_gram6_run0_eq (box5091_9_gram6_run8_eq)

def box5091_9_gram6 : Tree 12 := .close 9 0x32103276217371626130213032b7b3766072
private theorem box5091_9_gram6_checked : box5091_9_gram6.checkToFrom row5091Orientation.signs (fun _ => false) box5091_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box5091_9_gram6_run (by decide +kernel)

private def box5091_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram5_right.bind (run row5091Orientation.signs 8 0x637276327261762161302130321032766173607271627132603271302130321032b7b27672637063b37260726032213032107263213032b7b376))).map Grid.toRows)
private def box5091_9_gram7_run0 : Option (Grid 12) := box5091_9_gram7_run0Rows.map Grid.ofRows
private theorem box5091_9_gram7_run0_eq : (box5091_9_gram5_right.bind (run row5091Orientation.signs 8 0x637276327261762161302130321032766173607271627132603271302130321032b7b27672637063b37260726032213032107263213032b7b376)) = box5091_9_gram7_run0 := by decide +kernel

private def box5091_9_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram7_run0.bind (run row5091Orientation.signs 8 0x637276327261762161302130321032766173607271627132603271302130321032b7b27672637063b372))).map Grid.toRows)
private def box5091_9_gram7_run8 : Option (Grid 12) := box5091_9_gram7_run8Rows.map Grid.ofRows
private theorem box5091_9_gram7_run8_eq : (box5091_9_gram7_run0.bind (run row5091Orientation.signs 8 0x637276327261762161302130321032766173607271627132603271302130321032b7b27672637063b372)) = box5091_9_gram7_run8 := by decide +kernel

private def box5091_9_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram7_run8.bind (run row5091Orientation.signs 8 0x6372763272617621613021303210327661736072716271326032))).map Grid.toRows)
private def box5091_9_gram7_run16 : Option (Grid 12) := box5091_9_gram7_run16Rows.map Grid.ofRows
private theorem box5091_9_gram7_run16_eq : (box5091_9_gram7_run8.bind (run row5091Orientation.signs 8 0x6372763272617621613021303210327661736072716271326032)) = box5091_9_gram7_run16 := by decide +kernel

private def box5091_9_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram7_run16.bind (run row5091Orientation.signs 5 0x63727632726176216130))).map Grid.toRows)
private def box5091_9_gram7_run24 : Option (Grid 12) := box5091_9_gram7_run24Rows.map Grid.ofRows
private theorem box5091_9_gram7_run24_eq : (box5091_9_gram7_run16.bind (run row5091Orientation.signs 5 0x63727632726176216130)) = box5091_9_gram7_run24 := by decide +kernel

private theorem box5091_9_gram7_run : box5091_9_gram5_right.bind (run row5091Orientation.signs 29 0x637276327261762161302130321032766173607271627132603271302130321032b7b27672637063b37260726032213032107263213032b7b376) = box5091_9_gram7_run24 :=
  run_from_eq row5091Orientation.signs 8 21 0x637276327261762161302130321032766173607271627132603271302130321032b7b27672637063b37260726032213032107263213032b7b376 box5091_9_gram7_run0_eq (run_from_eq row5091Orientation.signs 8 13 0x637276327261762161302130321032766173607271627132603271302130321032b7b27672637063b372 box5091_9_gram7_run8_eq (run_from_eq row5091Orientation.signs 8 5 0x6372763272617621613021303210327661736072716271326032 box5091_9_gram7_run16_eq (box5091_9_gram7_run24_eq)))

def box5091_9_gram7 : Tree 12 := .close 29 0x637276327261762161302130321032766173607271627132603271302130321032b7b27672637063b37260726032213032107263213032b7b376
private theorem box5091_9_gram7_checked : box5091_9_gram7.checkToFrom row5091Orientation.signs (fun _ => false) box5091_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box5091_9_gram7_run (by decide +kernel)

def box5091_9_gram5 : Tree 12 := .split 0 0x0 6 7 (93965960376537) box5091_9_gram6 box5091_9_gram7
private theorem box5091_9_gram5_checked : box5091_9_gram5.checkToFrom row5091Orientation.signs (fun _ => false) box5091_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box5091_9_gram5_run box5091_9_gram5_left_eq box5091_9_gram5_right_eq box5091_9_gram6_checked box5091_9_gram7_checked

private def box5091_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram4_right.bind (run row5091Orientation.signs 8 0x534143215130213032baa375a26542515341a67551625062))).map Grid.toRows)
private def box5091_9_gram8_run0 : Option (Grid 12) := box5091_9_gram8_run0Rows.map Grid.ofRows
private theorem box5091_9_gram8_run0_eq : (box5091_9_gram4_right.bind (run row5091Orientation.signs 8 0x534143215130213032baa375a26542515341a67551625062)) = box5091_9_gram8_run0 := by decide +kernel

private def box5091_9_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram8_run0.bind (run row5091Orientation.signs 4 0x5341432151302130))).map Grid.toRows)
private def box5091_9_gram8_run8 : Option (Grid 12) := box5091_9_gram8_run8Rows.map Grid.ofRows
private theorem box5091_9_gram8_run8_eq : (box5091_9_gram8_run0.bind (run row5091Orientation.signs 4 0x5341432151302130)) = box5091_9_gram8_run8 := by decide +kernel

private theorem box5091_9_gram8_run : box5091_9_gram4_right.bind (run row5091Orientation.signs 12 0x534143215130213032baa375a26542515341a67551625062) = box5091_9_gram8_run8 :=
  run_from_eq row5091Orientation.signs 8 4 0x534143215130213032baa375a26542515341a67551625062 box5091_9_gram8_run0_eq (box5091_9_gram8_run8_eq)

def box5091_9_gram8 : Tree 12 := .close 12 0x534143215130213032baa375a26542515341a67551625062
private theorem box5091_9_gram8_checked : box5091_9_gram8.checkToFrom row5091Orientation.signs (fun _ => false) box5091_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box5091_9_gram8_run (by decide +kernel)

def box5091_9_gram4 : Tree 12 := .split 7 0x603242103210213032b7a387b376 5 6 (63878926217520) box5091_9_gram5 box5091_9_gram8
private theorem box5091_9_gram4_checked : box5091_9_gram4.checkToFrom row5091Orientation.signs (fun _ => false) box5091_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box5091_9_gram4_run box5091_9_gram4_left_eq box5091_9_gram4_right_eq box5091_9_gram5_checked box5091_9_gram8_checked

def box5091_9_gram2 : Tree 12 := .split 0 0x0 6 7 (71835605568390) box5091_9_gram3 box5091_9_gram4
private theorem box5091_9_gram2_checked : box5091_9_gram2.checkToFrom row5091Orientation.signs (fun _ => false) box5091_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box5091_9_gram2_run box5091_9_gram2_left_eq box5091_9_gram2_right_eq box5091_9_gram3_checked box5091_9_gram4_checked

private def box5091_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram1_right.bind (run row5091Orientation.signs 8 0x204142314031435042502130541032b7b365516250626052))).map Grid.toRows)
private def box5091_9_gram9_run0 : Option (Grid 12) := box5091_9_gram9_run0Rows.map Grid.ofRows
private theorem box5091_9_gram9_run0_eq : (box5091_9_gram1_right.bind (run row5091Orientation.signs 8 0x204142314031435042502130541032b7b365516250626052)) = box5091_9_gram9_run0 := by decide +kernel

private def box5091_9_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram9_run0.bind (run row5091Orientation.signs 4 0x2041423140314350))).map Grid.toRows)
private def box5091_9_gram9_run8 : Option (Grid 12) := box5091_9_gram9_run8Rows.map Grid.ofRows
private theorem box5091_9_gram9_run8_eq : (box5091_9_gram9_run0.bind (run row5091Orientation.signs 4 0x2041423140314350)) = box5091_9_gram9_run8 := by decide +kernel

private theorem box5091_9_gram9_run : box5091_9_gram1_right.bind (run row5091Orientation.signs 12 0x204142314031435042502130541032b7b365516250626052) = box5091_9_gram9_run8 :=
  run_from_eq row5091Orientation.signs 8 4 0x204142314031435042502130541032b7b365516250626052 box5091_9_gram9_run0_eq (box5091_9_gram9_run8_eq)

def box5091_9_gram9 : Tree 12 := .close 12 0x204142314031435042502130541032b7b365516250626052
private theorem box5091_9_gram9_checked : box5091_9_gram9.checkToFrom row5091Orientation.signs (fun _ => false) box5091_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box5091_9_gram9_run (by decide +kernel)

def box5091_9_gram1 : Tree 12 := .split 4 0x6032321021303210 5 6 (104440445573127) box5091_9_gram2 box5091_9_gram9
private theorem box5091_9_gram1_checked : box5091_9_gram1.checkToFrom row5091Orientation.signs (fun _ => false) box5091_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box5091_9_gram1_run box5091_9_gram1_left_eq box5091_9_gram1_right_eq box5091_9_gram2_checked box5091_9_gram9_checked

private def box5091_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram0_right.bind (run row5091Orientation.signs 8 0x32102130321032612130321032612130321032612130321085a7827676a565728762326121303210))).map Grid.toRows)
private def box5091_9_gram10_run0 : Option (Grid 12) := box5091_9_gram10_run0Rows.map Grid.ofRows
private theorem box5091_9_gram10_run0_eq : (box5091_9_gram0_right.bind (run row5091Orientation.signs 8 0x32102130321032612130321032612130321032612130321085a7827676a565728762326121303210)) = box5091_9_gram10_run0 := by decide +kernel

private def box5091_9_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram10_run0.bind (run row5091Orientation.signs 8 0x321021303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5091_9_gram10_run8 : Option (Grid 12) := box5091_9_gram10_run8Rows.map Grid.ofRows
private theorem box5091_9_gram10_run8_eq : (box5091_9_gram10_run0.bind (run row5091Orientation.signs 8 0x321021303210326121303210326121303210326121303210)) = box5091_9_gram10_run8 := by decide +kernel

private def box5091_9_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram10_run8.bind (run row5091Orientation.signs 4 0x3210213032103261))).map Grid.toRows)
private def box5091_9_gram10_run16 : Option (Grid 12) := box5091_9_gram10_run16Rows.map Grid.ofRows
private theorem box5091_9_gram10_run16_eq : (box5091_9_gram10_run8.bind (run row5091Orientation.signs 4 0x3210213032103261)) = box5091_9_gram10_run16 := by decide +kernel

private theorem box5091_9_gram10_run : box5091_9_gram0_right.bind (run row5091Orientation.signs 20 0x32102130321032612130321032612130321032612130321085a7827676a565728762326121303210) = box5091_9_gram10_run16 :=
  run_from_eq row5091Orientation.signs 8 12 0x32102130321032612130321032612130321032612130321085a7827676a565728762326121303210 box5091_9_gram10_run0_eq (run_from_eq row5091Orientation.signs 8 4 0x321021303210326121303210326121303210326121303210 box5091_9_gram10_run8_eq (box5091_9_gram10_run16_eq))

private def box5091_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_9_gram10_run16 0 0 5 6 (77773444222663) false).map Grid.toRows)
private def box5091_9_gram10_left : Option (Grid 12) := box5091_9_gram10_leftRows.map Grid.ofRows
private theorem box5091_9_gram10_left_eq : splitChild? row5091Orientation.signs box5091_9_gram10_run16 0 0 5 6 (77773444222663) false = box5091_9_gram10_left := by decide +kernel

private def box5091_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_9_gram10_run16 0 0 5 6 (77773444222663) true).map Grid.toRows)
private def box5091_9_gram10_right : Option (Grid 12) := box5091_9_gram10_rightRows.map Grid.ofRows
private theorem box5091_9_gram10_right_eq : splitChild? row5091Orientation.signs box5091_9_gram10_run16 0 0 5 6 (77773444222663) true = box5091_9_gram10_right := by decide +kernel

private def box5091_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram10_left.bind (run row5091Orientation.signs 2 0x76a5a675))).map Grid.toRows)
private def box5091_9_gram11_run0 : Option (Grid 12) := box5091_9_gram11_run0Rows.map Grid.ofRows
private theorem box5091_9_gram11_run0_eq : (box5091_9_gram10_left.bind (run row5091Orientation.signs 2 0x76a5a675)) = box5091_9_gram11_run0 := by decide +kernel

private theorem box5091_9_gram11_run : box5091_9_gram10_left.bind (run row5091Orientation.signs 2 0x76a5a675) = box5091_9_gram11_run0 :=
  box5091_9_gram11_run0_eq

private def box5091_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_9_gram11_run0 0 0 6 7 (143331078251066) false).map Grid.toRows)
private def box5091_9_gram11_left : Option (Grid 12) := box5091_9_gram11_leftRows.map Grid.ofRows
private theorem box5091_9_gram11_left_eq : splitChild? row5091Orientation.signs box5091_9_gram11_run0 0 0 6 7 (143331078251066) false = box5091_9_gram11_left := by decide +kernel

private def box5091_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_9_gram11_run0 0 0 6 7 (143331078251066) true).map Grid.toRows)
private def box5091_9_gram11_right : Option (Grid 12) := box5091_9_gram11_rightRows.map Grid.ofRows
private theorem box5091_9_gram11_right_eq : splitChild? row5091Orientation.signs box5091_9_gram11_run0 0 0 6 7 (143331078251066) true = box5091_9_gram11_right := by decide +kernel

private def box5091_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram11_left.bind (run row5091Orientation.signs 8 0x403143818143438181434381a2b38143438185a7a38787b68162b83293b7b3768276))).map Grid.toRows)
private def box5091_9_gram12_run0 : Option (Grid 12) := box5091_9_gram12_run0Rows.map Grid.ofRows
private theorem box5091_9_gram12_run0_eq : (box5091_9_gram11_left.bind (run row5091Orientation.signs 8 0x403143818143438181434381a2b38143438185a7a38787b68162b83293b7b3768276)) = box5091_9_gram12_run0 := by decide +kernel

private def box5091_9_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram12_run0.bind (run row5091Orientation.signs 8 0x403143818143438181434381a2b381434381))).map Grid.toRows)
private def box5091_9_gram12_run8 : Option (Grid 12) := box5091_9_gram12_run8Rows.map Grid.ofRows
private theorem box5091_9_gram12_run8_eq : (box5091_9_gram12_run0.bind (run row5091Orientation.signs 8 0x403143818143438181434381a2b381434381)) = box5091_9_gram12_run8 := by decide +kernel

private def box5091_9_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram12_run8.bind (run row5091Orientation.signs 1 0x4031))).map Grid.toRows)
private def box5091_9_gram12_run16 : Option (Grid 12) := box5091_9_gram12_run16Rows.map Grid.ofRows
private theorem box5091_9_gram12_run16_eq : (box5091_9_gram12_run8.bind (run row5091Orientation.signs 1 0x4031)) = box5091_9_gram12_run16 := by decide +kernel

private theorem box5091_9_gram12_run : box5091_9_gram11_left.bind (run row5091Orientation.signs 17 0x403143818143438181434381a2b38143438185a7a38787b68162b83293b7b3768276) = box5091_9_gram12_run16 :=
  run_from_eq row5091Orientation.signs 8 9 0x403143818143438181434381a2b38143438185a7a38787b68162b83293b7b3768276 box5091_9_gram12_run0_eq (run_from_eq row5091Orientation.signs 8 1 0x403143818143438181434381a2b381434381 box5091_9_gram12_run8_eq (box5091_9_gram12_run16_eq))

private def box5091_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_9_gram12_run16 0 0 5 6 (50545425542288) false).map Grid.toRows)
private def box5091_9_gram12_left : Option (Grid 12) := box5091_9_gram12_leftRows.map Grid.ofRows
private theorem box5091_9_gram12_left_eq : splitChild? row5091Orientation.signs box5091_9_gram12_run16 0 0 5 6 (50545425542288) false = box5091_9_gram12_left := by decide +kernel

private def box5091_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_9_gram12_run16 0 0 5 6 (50545425542288) true).map Grid.toRows)
private def box5091_9_gram12_right : Option (Grid 12) := box5091_9_gram12_rightRows.map Grid.ofRows
private theorem box5091_9_gram12_right_eq : splitChild? row5091Orientation.signs box5091_9_gram12_run16 0 0 5 6 (50545425542288) true = box5091_9_gram12_right := by decide +kernel

private def box5091_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram12_left.bind (run row5091Orientation.signs 2 0xb5a39365))).map Grid.toRows)
private def box5091_9_gram13_run0 : Option (Grid 12) := box5091_9_gram13_run0Rows.map Grid.ofRows
private theorem box5091_9_gram13_run0_eq : (box5091_9_gram12_left.bind (run row5091Orientation.signs 2 0xb5a39365)) = box5091_9_gram13_run0 := by decide +kernel

private theorem box5091_9_gram13_run : box5091_9_gram12_left.bind (run row5091Orientation.signs 2 0xb5a39365) = box5091_9_gram13_run0 :=
  box5091_9_gram13_run0_eq

private def box5091_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_9_gram13_run0 0 0 6 7 (129713696717875) false).map Grid.toRows)
private def box5091_9_gram13_left : Option (Grid 12) := box5091_9_gram13_leftRows.map Grid.ofRows
private theorem box5091_9_gram13_left_eq : splitChild? row5091Orientation.signs box5091_9_gram13_run0 0 0 6 7 (129713696717875) false = box5091_9_gram13_left := by decide +kernel

private def box5091_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_9_gram13_run0 0 0 6 7 (129713696717875) true).map Grid.toRows)
private def box5091_9_gram13_right : Option (Grid 12) := box5091_9_gram13_rightRows.map Grid.ofRows
private theorem box5091_9_gram13_right_eq : splitChild? row5091Orientation.signs box5091_9_gram13_run0 0 0 6 7 (129713696717875) true = box5091_9_gram13_right := by decide +kernel

private def box5091_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram13_left.bind (run row5091Orientation.signs 8 0x51b991849853816261528532b132513293212130321032b783b6b28691849853925382538172b8328532713271302130321093ba32b785a787b683b6b2867263b83221305120321032b7b28670635063b8326032213053b732b7b286b876b576b3768276))).map Grid.toRows)
private def box5091_9_gram14_run0 : Option (Grid 12) := box5091_9_gram14_run0Rows.map Grid.ofRows
private theorem box5091_9_gram14_run0_eq : (box5091_9_gram13_left.bind (run row5091Orientation.signs 8 0x51b991849853816261528532b132513293212130321032b783b6b28691849853925382538172b8328532713271302130321093ba32b785a787b683b6b2867263b83221305120321032b7b28670635063b8326032213053b732b7b286b876b576b3768276)) = box5091_9_gram14_run0 := by decide +kernel

private def box5091_9_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram14_run0.bind (run row5091Orientation.signs 8 0x51b991849853816261528532b132513293212130321032b783b6b28691849853925382538172b8328532713271302130321093ba32b785a787b683b6b2867263b83221305120321032b7b28670635063b8326032))).map Grid.toRows)
private def box5091_9_gram14_run8 : Option (Grid 12) := box5091_9_gram14_run8Rows.map Grid.ofRows
private theorem box5091_9_gram14_run8_eq : (box5091_9_gram14_run0.bind (run row5091Orientation.signs 8 0x51b991849853816261528532b132513293212130321032b783b6b28691849853925382538172b8328532713271302130321093ba32b785a787b683b6b2867263b83221305120321032b7b28670635063b8326032)) = box5091_9_gram14_run8 := by decide +kernel

private def box5091_9_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram14_run8.bind (run row5091Orientation.signs 8 0x51b991849853816261528532b132513293212130321032b783b6b28691849853925382538172b8328532713271302130321093ba32b785a787b683b6b2867263b8322130))).map Grid.toRows)
private def box5091_9_gram14_run16 : Option (Grid 12) := box5091_9_gram14_run16Rows.map Grid.ofRows
private theorem box5091_9_gram14_run16_eq : (box5091_9_gram14_run8.bind (run row5091Orientation.signs 8 0x51b991849853816261528532b132513293212130321032b783b6b28691849853925382538172b8328532713271302130321093ba32b785a787b683b6b2867263b8322130)) = box5091_9_gram14_run16 := by decide +kernel

private def box5091_9_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram14_run16.bind (run row5091Orientation.signs 8 0x51b991849853816261528532b132513293212130321032b783b6b28691849853925382538172b8328532713271302130321093ba))).map Grid.toRows)
private def box5091_9_gram14_run24 : Option (Grid 12) := box5091_9_gram14_run24Rows.map Grid.ofRows
private theorem box5091_9_gram14_run24_eq : (box5091_9_gram14_run16.bind (run row5091Orientation.signs 8 0x51b991849853816261528532b132513293212130321032b783b6b28691849853925382538172b8328532713271302130321093ba)) = box5091_9_gram14_run24 := by decide +kernel

private def box5091_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram14_run24.bind (run row5091Orientation.signs 8 0x51b991849853816261528532b132513293212130321032b783b6b2869184985392538253))).map Grid.toRows)
private def box5091_9_gram14_run32 : Option (Grid 12) := box5091_9_gram14_run32Rows.map Grid.ofRows
private theorem box5091_9_gram14_run32_eq : (box5091_9_gram14_run24.bind (run row5091Orientation.signs 8 0x51b991849853816261528532b132513293212130321032b783b6b2869184985392538253)) = box5091_9_gram14_run32 := by decide +kernel

private def box5091_9_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram14_run32.bind (run row5091Orientation.signs 8 0x51b991849853816261528532b132513293212130))).map Grid.toRows)
private def box5091_9_gram14_run40 : Option (Grid 12) := box5091_9_gram14_run40Rows.map Grid.ofRows
private theorem box5091_9_gram14_run40_eq : (box5091_9_gram14_run32.bind (run row5091Orientation.signs 8 0x51b991849853816261528532b132513293212130)) = box5091_9_gram14_run40 := by decide +kernel

private def box5091_9_gram14_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram14_run40.bind (run row5091Orientation.signs 2 0x51b99184))).map Grid.toRows)
private def box5091_9_gram14_run48 : Option (Grid 12) := box5091_9_gram14_run48Rows.map Grid.ofRows
private theorem box5091_9_gram14_run48_eq : (box5091_9_gram14_run40.bind (run row5091Orientation.signs 2 0x51b99184)) = box5091_9_gram14_run48 := by decide +kernel

private theorem box5091_9_gram14_run : box5091_9_gram13_left.bind (run row5091Orientation.signs 50 0x51b991849853816261528532b132513293212130321032b783b6b28691849853925382538172b8328532713271302130321093ba32b785a787b683b6b2867263b83221305120321032b7b28670635063b8326032213053b732b7b286b876b576b3768276) = box5091_9_gram14_run48 :=
  run_from_eq row5091Orientation.signs 8 42 0x51b991849853816261528532b132513293212130321032b783b6b28691849853925382538172b8328532713271302130321093ba32b785a787b683b6b2867263b83221305120321032b7b28670635063b8326032213053b732b7b286b876b576b3768276 box5091_9_gram14_run0_eq (run_from_eq row5091Orientation.signs 8 34 0x51b991849853816261528532b132513293212130321032b783b6b28691849853925382538172b8328532713271302130321093ba32b785a787b683b6b2867263b83221305120321032b7b28670635063b8326032 box5091_9_gram14_run8_eq (run_from_eq row5091Orientation.signs 8 26 0x51b991849853816261528532b132513293212130321032b783b6b28691849853925382538172b8328532713271302130321093ba32b785a787b683b6b2867263b8322130 box5091_9_gram14_run16_eq (run_from_eq row5091Orientation.signs 8 18 0x51b991849853816261528532b132513293212130321032b783b6b28691849853925382538172b8328532713271302130321093ba box5091_9_gram14_run24_eq (run_from_eq row5091Orientation.signs 8 10 0x51b991849853816261528532b132513293212130321032b783b6b2869184985392538253 box5091_9_gram14_run32_eq (run_from_eq row5091Orientation.signs 8 2 0x51b991849853816261528532b132513293212130 box5091_9_gram14_run40_eq (box5091_9_gram14_run48_eq))))))

def box5091_9_gram14 : Tree 12 := .close 50 0x51b991849853816261528532b132513293212130321032b783b6b28691849853925382538172b8328532713271302130321093ba32b785a787b683b6b2867263b83221305120321032b7b28670635063b8326032213053b732b7b286b876b576b3768276
private theorem box5091_9_gram14_checked : box5091_9_gram14.checkToFrom row5091Orientation.signs (fun _ => false) box5091_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box5091_9_gram14_run (by decide +kernel)

private def box5091_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram13_right.bind (run row5091Orientation.signs 8 0x40314310408774959785549370839843804383728072873285324031432142702130321093ba53a7a387428787b632b6b2868276807672a5a975a365a2b39783748354837063b83260322130321093ba42a853b7a38787b683b632b6b286a975a365a265b5a3a4839763b832213093baa3b7a38787b632b6b286b8768576b3768276a67597657465))).map Grid.toRows)
private def box5091_9_gram15_run0 : Option (Grid 12) := box5091_9_gram15_run0Rows.map Grid.ofRows
private theorem box5091_9_gram15_run0_eq : (box5091_9_gram13_right.bind (run row5091Orientation.signs 8 0x40314310408774959785549370839843804383728072873285324031432142702130321093ba53a7a387428787b632b6b2868276807672a5a975a365a2b39783748354837063b83260322130321093ba42a853b7a38787b683b632b6b286a975a365a265b5a3a4839763b832213093baa3b7a38787b632b6b286b8768576b3768276a67597657465)) = box5091_9_gram15_run0 := by decide +kernel

private def box5091_9_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram15_run0.bind (run row5091Orientation.signs 8 0x40314310408774959785549370839843804383728072873285324031432142702130321093ba53a7a387428787b632b6b2868276807672a5a975a365a2b39783748354837063b83260322130321093ba42a853b7a38787b683b632b6b286a975a365a265b5a3a4839763b832213093baa3b7a38787b632b6))).map Grid.toRows)
private def box5091_9_gram15_run8 : Option (Grid 12) := box5091_9_gram15_run8Rows.map Grid.ofRows
private theorem box5091_9_gram15_run8_eq : (box5091_9_gram15_run0.bind (run row5091Orientation.signs 8 0x40314310408774959785549370839843804383728072873285324031432142702130321093ba53a7a387428787b632b6b2868276807672a5a975a365a2b39783748354837063b83260322130321093ba42a853b7a38787b683b632b6b286a975a365a265b5a3a4839763b832213093baa3b7a38787b632b6)) = box5091_9_gram15_run8 := by decide +kernel

private def box5091_9_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram15_run8.bind (run row5091Orientation.signs 8 0x40314310408774959785549370839843804383728072873285324031432142702130321093ba53a7a387428787b632b6b2868276807672a5a975a365a2b39783748354837063b83260322130321093ba42a853b7a38787b683b632b6b286a975a365a265b5a3a483))).map Grid.toRows)
private def box5091_9_gram15_run16 : Option (Grid 12) := box5091_9_gram15_run16Rows.map Grid.ofRows
private theorem box5091_9_gram15_run16_eq : (box5091_9_gram15_run8.bind (run row5091Orientation.signs 8 0x40314310408774959785549370839843804383728072873285324031432142702130321093ba53a7a387428787b632b6b2868276807672a5a975a365a2b39783748354837063b83260322130321093ba42a853b7a38787b683b632b6b286a975a365a265b5a3a483)) = box5091_9_gram15_run16 := by decide +kernel

private def box5091_9_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram15_run16.bind (run row5091Orientation.signs 8 0x40314310408774959785549370839843804383728072873285324031432142702130321093ba53a7a387428787b632b6b2868276807672a5a975a365a2b39783748354837063b83260322130321093ba42a853b7a38787b6))).map Grid.toRows)
private def box5091_9_gram15_run24 : Option (Grid 12) := box5091_9_gram15_run24Rows.map Grid.ofRows
private theorem box5091_9_gram15_run24_eq : (box5091_9_gram15_run16.bind (run row5091Orientation.signs 8 0x40314310408774959785549370839843804383728072873285324031432142702130321093ba53a7a387428787b632b6b2868276807672a5a975a365a2b39783748354837063b83260322130321093ba42a853b7a38787b6)) = box5091_9_gram15_run24 := by decide +kernel

private def box5091_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram15_run24.bind (run row5091Orientation.signs 8 0x40314310408774959785549370839843804383728072873285324031432142702130321093ba53a7a387428787b632b6b2868276807672a5a975a365a2b39783748354837063b832))).map Grid.toRows)
private def box5091_9_gram15_run32 : Option (Grid 12) := box5091_9_gram15_run32Rows.map Grid.ofRows
private theorem box5091_9_gram15_run32_eq : (box5091_9_gram15_run24.bind (run row5091Orientation.signs 8 0x40314310408774959785549370839843804383728072873285324031432142702130321093ba53a7a387428787b632b6b2868276807672a5a975a365a2b39783748354837063b832)) = box5091_9_gram15_run32 := by decide +kernel

private def box5091_9_gram15_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram15_run32.bind (run row5091Orientation.signs 8 0x40314310408774959785549370839843804383728072873285324031432142702130321093ba53a7a387428787b632b6b2868276807672a5))).map Grid.toRows)
private def box5091_9_gram15_run40 : Option (Grid 12) := box5091_9_gram15_run40Rows.map Grid.ofRows
private theorem box5091_9_gram15_run40_eq : (box5091_9_gram15_run32.bind (run row5091Orientation.signs 8 0x40314310408774959785549370839843804383728072873285324031432142702130321093ba53a7a387428787b632b6b2868276807672a5)) = box5091_9_gram15_run40 := by decide +kernel

private def box5091_9_gram15_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram15_run40.bind (run row5091Orientation.signs 8 0x40314310408774959785549370839843804383728072873285324031432142702130321093ba53a7))).map Grid.toRows)
private def box5091_9_gram15_run48 : Option (Grid 12) := box5091_9_gram15_run48Rows.map Grid.ofRows
private theorem box5091_9_gram15_run48_eq : (box5091_9_gram15_run40.bind (run row5091Orientation.signs 8 0x40314310408774959785549370839843804383728072873285324031432142702130321093ba53a7)) = box5091_9_gram15_run48 := by decide +kernel

private def box5091_9_gram15_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram15_run48.bind (run row5091Orientation.signs 8 0x403143104087749597855493708398438043837280728732))).map Grid.toRows)
private def box5091_9_gram15_run56 : Option (Grid 12) := box5091_9_gram15_run56Rows.map Grid.ofRows
private theorem box5091_9_gram15_run56_eq : (box5091_9_gram15_run48.bind (run row5091Orientation.signs 8 0x403143104087749597855493708398438043837280728732)) = box5091_9_gram15_run56 := by decide +kernel

private def box5091_9_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram15_run56.bind (run row5091Orientation.signs 4 0x4031431040877495))).map Grid.toRows)
private def box5091_9_gram15_run64 : Option (Grid 12) := box5091_9_gram15_run64Rows.map Grid.ofRows
private theorem box5091_9_gram15_run64_eq : (box5091_9_gram15_run56.bind (run row5091Orientation.signs 4 0x4031431040877495)) = box5091_9_gram15_run64 := by decide +kernel

private theorem box5091_9_gram15_run : box5091_9_gram13_right.bind (run row5091Orientation.signs 68 0x40314310408774959785549370839843804383728072873285324031432142702130321093ba53a7a387428787b632b6b2868276807672a5a975a365a2b39783748354837063b83260322130321093ba42a853b7a38787b683b632b6b286a975a365a265b5a3a4839763b832213093baa3b7a38787b632b6b286b8768576b3768276a67597657465) = box5091_9_gram15_run64 :=
  run_from_eq row5091Orientation.signs 8 60 0x40314310408774959785549370839843804383728072873285324031432142702130321093ba53a7a387428787b632b6b2868276807672a5a975a365a2b39783748354837063b83260322130321093ba42a853b7a38787b683b632b6b286a975a365a265b5a3a4839763b832213093baa3b7a38787b632b6b286b8768576b3768276a67597657465 box5091_9_gram15_run0_eq (run_from_eq row5091Orientation.signs 8 52 0x40314310408774959785549370839843804383728072873285324031432142702130321093ba53a7a387428787b632b6b2868276807672a5a975a365a2b39783748354837063b83260322130321093ba42a853b7a38787b683b632b6b286a975a365a265b5a3a4839763b832213093baa3b7a38787b632b6 box5091_9_gram15_run8_eq (run_from_eq row5091Orientation.signs 8 44 0x40314310408774959785549370839843804383728072873285324031432142702130321093ba53a7a387428787b632b6b2868276807672a5a975a365a2b39783748354837063b83260322130321093ba42a853b7a38787b683b632b6b286a975a365a265b5a3a483 box5091_9_gram15_run16_eq (run_from_eq row5091Orientation.signs 8 36 0x40314310408774959785549370839843804383728072873285324031432142702130321093ba53a7a387428787b632b6b2868276807672a5a975a365a2b39783748354837063b83260322130321093ba42a853b7a38787b6 box5091_9_gram15_run24_eq (run_from_eq row5091Orientation.signs 8 28 0x40314310408774959785549370839843804383728072873285324031432142702130321093ba53a7a387428787b632b6b2868276807672a5a975a365a2b39783748354837063b832 box5091_9_gram15_run32_eq (run_from_eq row5091Orientation.signs 8 20 0x40314310408774959785549370839843804383728072873285324031432142702130321093ba53a7a387428787b632b6b2868276807672a5 box5091_9_gram15_run40_eq (run_from_eq row5091Orientation.signs 8 12 0x40314310408774959785549370839843804383728072873285324031432142702130321093ba53a7 box5091_9_gram15_run48_eq (run_from_eq row5091Orientation.signs 8 4 0x403143104087749597855493708398438043837280728732 box5091_9_gram15_run56_eq (box5091_9_gram15_run64_eq))))))))

def box5091_9_gram15 : Tree 12 := .close 68 0x40314310408774959785549370839843804383728072873285324031432142702130321093ba53a7a387428787b632b6b2868276807672a5a975a365a2b39783748354837063b83260322130321093ba42a853b7a38787b683b632b6b286a975a365a265b5a3a4839763b832213093baa3b7a38787b632b6b286b8768576b3768276a67597657465
private theorem box5091_9_gram15_checked : box5091_9_gram15.checkToFrom row5091Orientation.signs (fun _ => false) box5091_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box5091_9_gram15_run (by decide +kernel)

def box5091_9_gram13 : Tree 12 := .split 2 0xb5a39365 6 7 (129713696717875) box5091_9_gram14 box5091_9_gram15
private theorem box5091_9_gram13_checked : box5091_9_gram13.checkToFrom row5091Orientation.signs (fun _ => false) box5091_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box5091_9_gram13_run box5091_9_gram13_left_eq box5091_9_gram13_right_eq box5091_9_gram14_checked box5091_9_gram15_checked

private def box5091_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram12_right.bind (run row5091Orientation.signs 8 0x70a5a075a0737063506360535362a06250626032a38732a58765a265))).map Grid.toRows)
private def box5091_9_gram16_run0 : Option (Grid 12) := box5091_9_gram16_run0Rows.map Grid.ofRows
private theorem box5091_9_gram16_run0_eq : (box5091_9_gram12_right.bind (run row5091Orientation.signs 8 0x70a5a075a0737063506360535362a06250626032a38732a58765a265)) = box5091_9_gram16_run0 := by decide +kernel

private def box5091_9_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram16_run0.bind (run row5091Orientation.signs 6 0x70a5a075a073706350636053))).map Grid.toRows)
private def box5091_9_gram16_run8 : Option (Grid 12) := box5091_9_gram16_run8Rows.map Grid.ofRows
private theorem box5091_9_gram16_run8_eq : (box5091_9_gram16_run0.bind (run row5091Orientation.signs 6 0x70a5a075a073706350636053)) = box5091_9_gram16_run8 := by decide +kernel

private theorem box5091_9_gram16_run : box5091_9_gram12_right.bind (run row5091Orientation.signs 14 0x70a5a075a0737063506360535362a06250626032a38732a58765a265) = box5091_9_gram16_run8 :=
  run_from_eq row5091Orientation.signs 8 6 0x70a5a075a0737063506360535362a06250626032a38732a58765a265 box5091_9_gram16_run0_eq (box5091_9_gram16_run8_eq)

def box5091_9_gram16 : Tree 12 := .close 14 0x70a5a075a0737063506360535362a06250626032a38732a58765a265
private theorem box5091_9_gram16_checked : box5091_9_gram16.checkToFrom row5091Orientation.signs (fun _ => false) box5091_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box5091_9_gram16_run (by decide +kernel)

def box5091_9_gram12 : Tree 12 := .split 17 0x403143818143438181434381a2b38143438185a7a38787b68162b83293b7b3768276 5 6 (50545425542288) box5091_9_gram13 box5091_9_gram16
private theorem box5091_9_gram12_checked : box5091_9_gram12.checkToFrom row5091Orientation.signs (fun _ => false) box5091_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box5091_9_gram12_run box5091_9_gram12_left_eq box5091_9_gram12_right_eq box5091_9_gram13_checked box5091_9_gram16_checked

private def box5091_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram11_right.bind (run row5091Orientation.signs 8 0x31203287827687a572a5a285728383728352321085a753a7a38787a572a5a2852130a3b785a732b68576b376a27682768762))).map Grid.toRows)
private def box5091_9_gram17_run0 : Option (Grid 12) := box5091_9_gram17_run0Rows.map Grid.ofRows
private theorem box5091_9_gram17_run0_eq : (box5091_9_gram11_right.bind (run row5091Orientation.signs 8 0x31203287827687a572a5a285728383728352321085a753a7a38787a572a5a2852130a3b785a732b68576b376a27682768762)) = box5091_9_gram17_run0 := by decide +kernel

private def box5091_9_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram17_run0.bind (run row5091Orientation.signs 8 0x31203287827687a572a5a285728383728352321085a753a7a38787a572a5a2852130))).map Grid.toRows)
private def box5091_9_gram17_run8 : Option (Grid 12) := box5091_9_gram17_run8Rows.map Grid.ofRows
private theorem box5091_9_gram17_run8_eq : (box5091_9_gram17_run0.bind (run row5091Orientation.signs 8 0x31203287827687a572a5a285728383728352321085a753a7a38787a572a5a2852130)) = box5091_9_gram17_run8 := by decide +kernel

private def box5091_9_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram17_run8.bind (run row5091Orientation.signs 8 0x31203287827687a572a5a285728383728352))).map Grid.toRows)
private def box5091_9_gram17_run16 : Option (Grid 12) := box5091_9_gram17_run16Rows.map Grid.ofRows
private theorem box5091_9_gram17_run16_eq : (box5091_9_gram17_run8.bind (run row5091Orientation.signs 8 0x31203287827687a572a5a285728383728352)) = box5091_9_gram17_run16 := by decide +kernel

private def box5091_9_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram17_run16.bind (run row5091Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5091_9_gram17_run24 : Option (Grid 12) := box5091_9_gram17_run24Rows.map Grid.ofRows
private theorem box5091_9_gram17_run24_eq : (box5091_9_gram17_run16.bind (run row5091Orientation.signs 1 0x3120)) = box5091_9_gram17_run24 := by decide +kernel

private theorem box5091_9_gram17_run : box5091_9_gram11_right.bind (run row5091Orientation.signs 25 0x31203287827687a572a5a285728383728352321085a753a7a38787a572a5a2852130a3b785a732b68576b376a27682768762) = box5091_9_gram17_run24 :=
  run_from_eq row5091Orientation.signs 8 17 0x31203287827687a572a5a285728383728352321085a753a7a38787a572a5a2852130a3b785a732b68576b376a27682768762 box5091_9_gram17_run0_eq (run_from_eq row5091Orientation.signs 8 9 0x31203287827687a572a5a285728383728352321085a753a7a38787a572a5a2852130 box5091_9_gram17_run8_eq (run_from_eq row5091Orientation.signs 8 1 0x31203287827687a572a5a285728383728352 box5091_9_gram17_run16_eq (box5091_9_gram17_run24_eq)))

def box5091_9_gram17 : Tree 12 := .close 25 0x31203287827687a572a5a285728383728352321085a753a7a38787a572a5a2852130a3b785a732b68576b376a27682768762
private theorem box5091_9_gram17_checked : box5091_9_gram17.checkToFrom row5091Orientation.signs (fun _ => false) box5091_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box5091_9_gram17_run (by decide +kernel)

def box5091_9_gram11 : Tree 12 := .split 2 0x76a5a675 6 7 (143331078251066) box5091_9_gram12 box5091_9_gram17
private theorem box5091_9_gram11_checked : box5091_9_gram11.checkToFrom row5091Orientation.signs (fun _ => false) box5091_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box5091_9_gram11_run box5091_9_gram11_left_eq box5091_9_gram11_right_eq box5091_9_gram12_checked box5091_9_gram17_checked

private def box5091_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_9_gram10_right.bind (run row5091Orientation.signs 5 0x75a885a7857687a58562))).map Grid.toRows)
private def box5091_9_gram18_run0 : Option (Grid 12) := box5091_9_gram18_run0Rows.map Grid.ofRows
private theorem box5091_9_gram18_run0_eq : (box5091_9_gram10_right.bind (run row5091Orientation.signs 5 0x75a885a7857687a58562)) = box5091_9_gram18_run0 := by decide +kernel

private theorem box5091_9_gram18_run : box5091_9_gram10_right.bind (run row5091Orientation.signs 5 0x75a885a7857687a58562) = box5091_9_gram18_run0 :=
  box5091_9_gram18_run0_eq

def box5091_9_gram18 : Tree 12 := .close 5 0x75a885a7857687a58562
private theorem box5091_9_gram18_checked : box5091_9_gram18.checkToFrom row5091Orientation.signs (fun _ => false) box5091_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box5091_9_gram18_run (by decide +kernel)

def box5091_9_gram10 : Tree 12 := .split 20 0x32102130321032612130321032612130321032612130321085a7827676a565728762326121303210 5 6 (77773444222663) box5091_9_gram11 box5091_9_gram18
private theorem box5091_9_gram10_checked : box5091_9_gram10.checkToFrom row5091Orientation.signs (fun _ => false) box5091_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box5091_9_gram10_run box5091_9_gram10_left_eq box5091_9_gram10_right_eq box5091_9_gram11_checked box5091_9_gram18_checked

def box5091_9_gram0 : Tree 12 := .split 15 0x32614031213032103261213032103261213065b2438132612130b5a95163 6 7 (116096315184685) box5091_9_gram1 box5091_9_gram10
private theorem box5091_9_gram0_checked : box5091_9_gram0.checkToFrom row5091Orientation.signs (fun _ => false) box5091_9_start = true :=
  Tree.checkToFrom_split_eq box5091_9_gram0_run box5091_9_gram0_left_eq box5091_9_gram0_right_eq box5091_9_gram1_checked box5091_9_gram10_checked

def box5091_9 : CoherenceTree 12 := .box box5091_9_gram0

theorem box5091_9_checked : box5091_9.withAngles row5091Pattern row5091Orientation.signs row5091Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5091Pattern) (s := row5091Orientation.signs) (cuts := row5091Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box5091_9_gram0)
    box5091_9_start_eq box5091_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
