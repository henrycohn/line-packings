module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11412 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11412_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11412Pattern row11412Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box11412_11_start : Option (Grid 12) := box11412_11_startRows.map Grid.ofRows
private theorem box11412_11_start_eq : (some (angleStart row11412Pattern row11412Cuts (207851678114774, 208221114021707))) = box11412_11_start := by decide +kernel

private def box11412_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_11_start.bind (run row11412Orientation.signs 21 0xb3726532603253767632653253766532537632767632653240316130b4a9537632766573b2637653b372))).map Grid.toRows)
private def box11412_11_gram0_run0 : Option (Grid 12) := box11412_11_gram0_run0Rows.map Grid.ofRows
private theorem box11412_11_gram0_run0_eq : (box11412_11_start.bind (run row11412Orientation.signs 21 0xb3726532603253767632653253766532537632767632653240316130b4a9537632766573b2637653b372)) = box11412_11_gram0_run0 := by decide +kernel

private theorem box11412_11_gram0_run : box11412_11_start.bind (run row11412Orientation.signs 21 0xb3726532603253767632653253766532537632767632653240316130b4a9537632766573b2637653b372) = box11412_11_gram0_run0 :=
  box11412_11_gram0_run0_eq

private def box11412_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_11_gram0_run0 0 0 6 10 (122064359494130) false).map Grid.toRows)
private def box11412_11_gram0_left : Option (Grid 12) := box11412_11_gram0_leftRows.map Grid.ofRows
private theorem box11412_11_gram0_left_eq : splitChild? row11412Orientation.signs box11412_11_gram0_run0 0 0 6 10 (122064359494130) false = box11412_11_gram0_left := by decide +kernel

private def box11412_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_11_gram0_run0 0 0 6 10 (122064359494130) true).map Grid.toRows)
private def box11412_11_gram0_right : Option (Grid 12) := box11412_11_gram0_rightRows.map Grid.ofRows
private theorem box11412_11_gram0_right_eq : splitChild? row11412Orientation.signs box11412_11_gram0_run0 0 0 6 10 (122064359494130) true = box11412_11_gram0_right := by decide +kernel

private def box11412_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_11_gram0_left.bind (run row11412Orientation.signs 3 0xa673a375a365))).map Grid.toRows)
private def box11412_11_gram1_run0 : Option (Grid 12) := box11412_11_gram1_run0Rows.map Grid.ofRows
private theorem box11412_11_gram1_run0_eq : (box11412_11_gram0_left.bind (run row11412Orientation.signs 3 0xa673a375a365)) = box11412_11_gram1_run0 := by decide +kernel

private theorem box11412_11_gram1_run : box11412_11_gram0_left.bind (run row11412Orientation.signs 3 0xa673a375a365) = box11412_11_gram1_run0 :=
  box11412_11_gram1_run0_eq

private def box11412_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_11_gram1_run0 0 0 6 10 (79923699359741) false).map Grid.toRows)
private def box11412_11_gram1_left : Option (Grid 12) := box11412_11_gram1_leftRows.map Grid.ofRows
private theorem box11412_11_gram1_left_eq : splitChild? row11412Orientation.signs box11412_11_gram1_run0 0 0 6 10 (79923699359741) false = box11412_11_gram1_left := by decide +kernel

private def box11412_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_11_gram1_run0 0 0 6 10 (79923699359741) true).map Grid.toRows)
private def box11412_11_gram1_right : Option (Grid 12) := box11412_11_gram1_rightRows.map Grid.ofRows
private theorem box11412_11_gram1_right_eq : splitChild? row11412Orientation.signs box11412_11_gram1_run0 0 0 6 10 (79923699359741) true = box11412_11_gram1_right := by decide +kernel

private def box11412_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_11_gram1_left.bind (run row11412Orientation.signs 5 0x537676a563a5a67565a3))).map Grid.toRows)
private def box11412_11_gram2_run0 : Option (Grid 12) := box11412_11_gram2_run0Rows.map Grid.ofRows
private theorem box11412_11_gram2_run0_eq : (box11412_11_gram1_left.bind (run row11412Orientation.signs 5 0x537676a563a5a67565a3)) = box11412_11_gram2_run0 := by decide +kernel

private theorem box11412_11_gram2_run : box11412_11_gram1_left.bind (run row11412Orientation.signs 5 0x537676a563a5a67565a3) = box11412_11_gram2_run0 :=
  box11412_11_gram2_run0_eq

def box11412_11_gram2 : Tree 12 := .close 5 0x537676a563a5a67565a3
private theorem box11412_11_gram2_checked : box11412_11_gram2.checkToFrom row11412Orientation.signs (fun _ => false) box11412_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box11412_11_gram2_run (by decide +kernel)

private def box11412_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_11_gram1_right.bind (run row11412Orientation.signs 22 0x65a3653263a8537676a5a36565a36573a653653263a85376327676a5a3656573653263a85376327676a5a365))).map Grid.toRows)
private def box11412_11_gram3_run0 : Option (Grid 12) := box11412_11_gram3_run0Rows.map Grid.ofRows
private theorem box11412_11_gram3_run0_eq : (box11412_11_gram1_right.bind (run row11412Orientation.signs 22 0x65a3653263a8537676a5a36565a36573a653653263a85376327676a5a3656573653263a85376327676a5a365)) = box11412_11_gram3_run0 := by decide +kernel

private theorem box11412_11_gram3_run : box11412_11_gram1_right.bind (run row11412Orientation.signs 22 0x65a3653263a8537676a5a36565a36573a653653263a85376327676a5a3656573653263a85376327676a5a365) = box11412_11_gram3_run0 :=
  box11412_11_gram3_run0_eq

def box11412_11_gram3 : Tree 12 := .close 22 0x65a3653263a8537676a5a36565a36573a653653263a85376327676a5a3656573653263a85376327676a5a365
private theorem box11412_11_gram3_checked : box11412_11_gram3.checkToFrom row11412Orientation.signs (fun _ => false) box11412_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box11412_11_gram3_run (by decide +kernel)

def box11412_11_gram1 : Tree 12 := .split 3 0xa673a375a365 6 10 (79923699359741) box11412_11_gram2 box11412_11_gram3
private theorem box11412_11_gram1_checked : box11412_11_gram1.checkToFrom row11412Orientation.signs (fun _ => false) box11412_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box11412_11_gram1_run box11412_11_gram1_left_eq box11412_11_gram1_right_eq box11412_11_gram2_checked box11412_11_gram3_checked

private def box11412_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_11_gram0_right.bind (run row11412Orientation.signs 2 0xa375a376))).map Grid.toRows)
private def box11412_11_gram4_run0 : Option (Grid 12) := box11412_11_gram4_run0Rows.map Grid.ofRows
private theorem box11412_11_gram4_run0_eq : (box11412_11_gram0_right.bind (run row11412Orientation.signs 2 0xa375a376)) = box11412_11_gram4_run0 := by decide +kernel

private theorem box11412_11_gram4_run : box11412_11_gram0_right.bind (run row11412Orientation.signs 2 0xa375a376) = box11412_11_gram4_run0 :=
  box11412_11_gram4_run0_eq

private def box11412_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_11_gram4_run0 0 0 6 10 (165142736757918) false).map Grid.toRows)
private def box11412_11_gram4_left : Option (Grid 12) := box11412_11_gram4_leftRows.map Grid.ofRows
private theorem box11412_11_gram4_left_eq : splitChild? row11412Orientation.signs box11412_11_gram4_run0 0 0 6 10 (165142736757918) false = box11412_11_gram4_left := by decide +kernel

private def box11412_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_11_gram4_run0 0 0 6 10 (165142736757918) true).map Grid.toRows)
private def box11412_11_gram4_right : Option (Grid 12) := box11412_11_gram4_rightRows.map Grid.ofRows
private theorem box11412_11_gram4_right_eq : splitChild? row11412Orientation.signs box11412_11_gram4_run0 0 0 6 10 (165142736757918) true = box11412_11_gram4_right := by decide +kernel

private def box11412_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_11_gram4_left.bind (run row11412Orientation.signs 4 0xb173b376613063a8))).map Grid.toRows)
private def box11412_11_gram5_run0 : Option (Grid 12) := box11412_11_gram5_run0Rows.map Grid.ofRows
private theorem box11412_11_gram5_run0_eq : (box11412_11_gram4_left.bind (run row11412Orientation.signs 4 0xb173b376613063a8)) = box11412_11_gram5_run0 := by decide +kernel

private theorem box11412_11_gram5_run : box11412_11_gram4_left.bind (run row11412Orientation.signs 4 0xb173b376613063a8) = box11412_11_gram5_run0 :=
  box11412_11_gram5_run0_eq

private def box11412_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_11_gram5_run0 0 0 6 7 (50049143579132) false).map Grid.toRows)
private def box11412_11_gram5_left : Option (Grid 12) := box11412_11_gram5_leftRows.map Grid.ofRows
private theorem box11412_11_gram5_left_eq : splitChild? row11412Orientation.signs box11412_11_gram5_run0 0 0 6 7 (50049143579132) false = box11412_11_gram5_left := by decide +kernel

private def box11412_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_11_gram5_run0 0 0 6 7 (50049143579132) true).map Grid.toRows)
private def box11412_11_gram5_right : Option (Grid 12) := box11412_11_gram5_rightRows.map Grid.ofRows
private theorem box11412_11_gram5_right_eq : splitChild? row11412Orientation.signs box11412_11_gram5_run0 0 0 6 7 (50049143579132) true = box11412_11_gram5_right := by decide +kernel

private def box11412_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_11_gram5_left.bind (run row11412Orientation.signs 10 0xb132b576b573b173653261322130b376b2763276))).map Grid.toRows)
private def box11412_11_gram6_run0 : Option (Grid 12) := box11412_11_gram6_run0Rows.map Grid.ofRows
private theorem box11412_11_gram6_run0_eq : (box11412_11_gram5_left.bind (run row11412Orientation.signs 10 0xb132b576b573b173653261322130b376b2763276)) = box11412_11_gram6_run0 := by decide +kernel

private theorem box11412_11_gram6_run : box11412_11_gram5_left.bind (run row11412Orientation.signs 10 0xb132b576b573b173653261322130b376b2763276) = box11412_11_gram6_run0 :=
  box11412_11_gram6_run0_eq

private def box11412_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_11_gram6_run0 0 0 6 10 (143603548126024) false).map Grid.toRows)
private def box11412_11_gram6_left : Option (Grid 12) := box11412_11_gram6_leftRows.map Grid.ofRows
private theorem box11412_11_gram6_left_eq : splitChild? row11412Orientation.signs box11412_11_gram6_run0 0 0 6 10 (143603548126024) false = box11412_11_gram6_left := by decide +kernel

private def box11412_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_11_gram6_run0 0 0 6 10 (143603548126024) true).map Grid.toRows)
private def box11412_11_gram6_right : Option (Grid 12) := box11412_11_gram6_rightRows.map Grid.ofRows
private theorem box11412_11_gram6_right_eq : splitChild? row11412Orientation.signs box11412_11_gram6_run0 0 0 6 10 (143603548126024) true = box11412_11_gram6_right := by decide +kernel

private def box11412_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_11_gram6_left.bind (run row11412Orientation.signs 8 0x63a7a376a36565a35376a36563a865a7))).map Grid.toRows)
private def box11412_11_gram7_run0 : Option (Grid 12) := box11412_11_gram7_run0Rows.map Grid.ofRows
private theorem box11412_11_gram7_run0_eq : (box11412_11_gram6_left.bind (run row11412Orientation.signs 8 0x63a7a376a36565a35376a36563a865a7)) = box11412_11_gram7_run0 := by decide +kernel

private theorem box11412_11_gram7_run : box11412_11_gram6_left.bind (run row11412Orientation.signs 8 0x63a7a376a36565a35376a36563a865a7) = box11412_11_gram7_run0 :=
  box11412_11_gram7_run0_eq

def box11412_11_gram7 : Tree 12 := .close 8 0x63a7a376a36565a35376a36563a865a7
private theorem box11412_11_gram7_checked : box11412_11_gram7.checkToFrom row11412Orientation.signs (fun _ => false) box11412_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box11412_11_gram7_run (by decide +kernel)

private def box11412_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_11_gram6_right.bind (run row11412Orientation.signs 32 0x32414231432132602130632043204210321042b960a892b64365a06421b3a0737032603264b1b4a192314031b3212130321092ba64b9619893b643764365a1b4b1a491a421b37083b263b13264b1b4a1b231b32191ba64b987a5a1b4b1a46172b132b4a1a27185a6b376a1b4b154a183518365738163613296ba63a885a6a163))).map Grid.toRows)
private def box11412_11_gram8_run0 : Option (Grid 12) := box11412_11_gram8_run0Rows.map Grid.ofRows
private theorem box11412_11_gram8_run0_eq : (box11412_11_gram6_right.bind (run row11412Orientation.signs 32 0x32414231432132602130632043204210321042b960a892b64365a06421b3a0737032603264b1b4a192314031b3212130321092ba64b9619893b643764365a1b4b1a491a421b37083b263b13264b1b4a1b231b32191ba64b987a5a1b4b1a46172b132b4a1a27185a6b376a1b4b154a183518365738163613296ba63a885a6a163)) = box11412_11_gram8_run0 := by decide +kernel

private def box11412_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_11_gram8_run0.bind (run row11412Orientation.signs 32 0x32414231432132602130632043204210321042b960a892b64365a06421b3a0737032603264b1b4a192314031b3212130321092ba64b9619893b643764365a1b4))).map Grid.toRows)
private def box11412_11_gram8_run32 : Option (Grid 12) := box11412_11_gram8_run32Rows.map Grid.ofRows
private theorem box11412_11_gram8_run32_eq : (box11412_11_gram8_run0.bind (run row11412Orientation.signs 32 0x32414231432132602130632043204210321042b960a892b64365a06421b3a0737032603264b1b4a192314031b3212130321092ba64b9619893b643764365a1b4)) = box11412_11_gram8_run32 := by decide +kernel

private theorem box11412_11_gram8_run : box11412_11_gram6_right.bind (run row11412Orientation.signs 64 0x32414231432132602130632043204210321042b960a892b64365a06421b3a0737032603264b1b4a192314031b3212130321092ba64b9619893b643764365a1b4b1a491a421b37083b263b13264b1b4a1b231b32191ba64b987a5a1b4b1a46172b132b4a1a27185a6b376a1b4b154a183518365738163613296ba63a885a6a163) = box11412_11_gram8_run32 :=
  run_from_eq row11412Orientation.signs 32 32 0x32414231432132602130632043204210321042b960a892b64365a06421b3a0737032603264b1b4a192314031b3212130321092ba64b9619893b643764365a1b4b1a491a421b37083b263b13264b1b4a1b231b32191ba64b987a5a1b4b1a46172b132b4a1a27185a6b376a1b4b154a183518365738163613296ba63a885a6a163 box11412_11_gram8_run0_eq (box11412_11_gram8_run32_eq)

def box11412_11_gram8 : Tree 12 := .close 64 0x32414231432132602130632043204210321042b960a892b64365a06421b3a0737032603264b1b4a192314031b3212130321092ba64b9619893b643764365a1b4b1a491a421b37083b263b13264b1b4a1b231b32191ba64b987a5a1b4b1a46172b132b4a1a27185a6b376a1b4b154a183518365738163613296ba63a885a6a163
private theorem box11412_11_gram8_checked : box11412_11_gram8.checkToFrom row11412Orientation.signs (fun _ => false) box11412_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box11412_11_gram8_run (by decide +kernel)

def box11412_11_gram6 : Tree 12 := .split 10 0xb132b576b573b173653261322130b376b2763276 6 10 (143603548126024) box11412_11_gram7 box11412_11_gram8
private theorem box11412_11_gram6_checked : box11412_11_gram6.checkToFrom row11412Orientation.signs (fun _ => false) box11412_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box11412_11_gram6_run box11412_11_gram6_left_eq box11412_11_gram6_right_eq box11412_11_gram7_checked box11412_11_gram8_checked

private def box11412_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_11_gram5_right.bind (run row11412Orientation.signs 16 0xb1545183b563817287626532b132213085a682a6b3765376b276a27565737263))).map Grid.toRows)
private def box11412_11_gram9_run0 : Option (Grid 12) := box11412_11_gram9_run0Rows.map Grid.ofRows
private theorem box11412_11_gram9_run0_eq : (box11412_11_gram5_right.bind (run row11412Orientation.signs 16 0xb1545183b563817287626532b132213085a682a6b3765376b276a27565737263)) = box11412_11_gram9_run0 := by decide +kernel

private theorem box11412_11_gram9_run : box11412_11_gram5_right.bind (run row11412Orientation.signs 16 0xb1545183b563817287626532b132213085a682a6b3765376b276a27565737263) = box11412_11_gram9_run0 :=
  box11412_11_gram9_run0_eq

def box11412_11_gram9 : Tree 12 := .close 16 0xb1545183b563817287626532b132213085a682a6b3765376b276a27565737263
private theorem box11412_11_gram9_checked : box11412_11_gram9.checkToFrom row11412Orientation.signs (fun _ => false) box11412_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box11412_11_gram9_run (by decide +kernel)

def box11412_11_gram5 : Tree 12 := .split 4 0xb173b376613063a8 6 7 (50049143579132) box11412_11_gram6 box11412_11_gram9
private theorem box11412_11_gram5_checked : box11412_11_gram5.checkToFrom row11412Orientation.signs (fun _ => false) box11412_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box11412_11_gram5_run box11412_11_gram5_left_eq box11412_11_gram5_right_eq box11412_11_gram6_checked box11412_11_gram9_checked

private def box11412_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_11_gram4_right.bind (run row11412Orientation.signs 5 0x72a587a396ba82a6a276))).map Grid.toRows)
private def box11412_11_gram10_run0 : Option (Grid 12) := box11412_11_gram10_run0Rows.map Grid.ofRows
private theorem box11412_11_gram10_run0_eq : (box11412_11_gram4_right.bind (run row11412Orientation.signs 5 0x72a587a396ba82a6a276)) = box11412_11_gram10_run0 := by decide +kernel

private theorem box11412_11_gram10_run : box11412_11_gram4_right.bind (run row11412Orientation.signs 5 0x72a587a396ba82a6a276) = box11412_11_gram10_run0 :=
  box11412_11_gram10_run0_eq

private def box11412_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_11_gram10_run0 0 0 6 7 (49519486787506) false).map Grid.toRows)
private def box11412_11_gram10_left : Option (Grid 12) := box11412_11_gram10_leftRows.map Grid.ofRows
private theorem box11412_11_gram10_left_eq : splitChild? row11412Orientation.signs box11412_11_gram10_run0 0 0 6 7 (49519486787506) false = box11412_11_gram10_left := by decide +kernel

private def box11412_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_11_gram10_run0 0 0 6 7 (49519486787506) true).map Grid.toRows)
private def box11412_11_gram10_right : Option (Grid 12) := box11412_11_gram10_rightRows.map Grid.ofRows
private theorem box11412_11_gram10_right_eq : splitChild? row11412Orientation.signs box11412_11_gram10_run0 0 0 6 7 (49519486787506) true = box11412_11_gram10_right := by decide +kernel

private def box11412_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_11_gram10_left.bind (run row11412Orientation.signs 32 0x3276a375a1b421b3b263b321b1a4b4a1b15487a3a183b57351a7b576b3765376a375a1b4b154a183b57365738753b37281726532b132213063a851a7b576537687a3a183a375b2638753b37281726532b130b37653763276a17672a5b0a4a083a073b2638753b3726172b062653270322130b4a963a8ba765376b276a27632767083b2636072))).map Grid.toRows)
private def box11412_11_gram11_run0 : Option (Grid 12) := box11412_11_gram11_run0Rows.map Grid.ofRows
private theorem box11412_11_gram11_run0_eq : (box11412_11_gram10_left.bind (run row11412Orientation.signs 32 0x3276a375a1b421b3b263b321b1a4b4a1b15487a3a183b57351a7b576b3765376a375a1b4b154a183b57365738753b37281726532b132213063a851a7b576537687a3a183a375b2638753b37281726532b130b37653763276a17672a5b0a4a083a073b2638753b3726172b062653270322130b4a963a8ba765376b276a27632767083b2636072)) = box11412_11_gram11_run0 := by decide +kernel

private def box11412_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_11_gram11_run0.bind (run row11412Orientation.signs 32 0x3276a375a1b421b3b263b321b1a4b4a1b15487a3a183b57351a7b576b3765376a375a1b4b154a183b57365738753b37281726532b132213063a851a7b576537687a3a183a375))).map Grid.toRows)
private def box11412_11_gram11_run32 : Option (Grid 12) := box11412_11_gram11_run32Rows.map Grid.ofRows
private theorem box11412_11_gram11_run32_eq : (box11412_11_gram11_run0.bind (run row11412Orientation.signs 32 0x3276a375a1b421b3b263b321b1a4b4a1b15487a3a183b57351a7b576b3765376a375a1b4b154a183b57365738753b37281726532b132213063a851a7b576537687a3a183a375)) = box11412_11_gram11_run32 := by decide +kernel

private def box11412_11_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_11_gram11_run32.bind (run row11412Orientation.signs 3 0x3276a375a1b4))).map Grid.toRows)
private def box11412_11_gram11_run64 : Option (Grid 12) := box11412_11_gram11_run64Rows.map Grid.ofRows
private theorem box11412_11_gram11_run64_eq : (box11412_11_gram11_run32.bind (run row11412Orientation.signs 3 0x3276a375a1b4)) = box11412_11_gram11_run64 := by decide +kernel

private theorem box11412_11_gram11_run : box11412_11_gram10_left.bind (run row11412Orientation.signs 67 0x3276a375a1b421b3b263b321b1a4b4a1b15487a3a183b57351a7b576b3765376a375a1b4b154a183b57365738753b37281726532b132213063a851a7b576537687a3a183a375b2638753b37281726532b130b37653763276a17672a5b0a4a083a073b2638753b3726172b062653270322130b4a963a8ba765376b276a27632767083b2636072) = box11412_11_gram11_run64 :=
  run_from_eq row11412Orientation.signs 32 35 0x3276a375a1b421b3b263b321b1a4b4a1b15487a3a183b57351a7b576b3765376a375a1b4b154a183b57365738753b37281726532b132213063a851a7b576537687a3a183a375b2638753b37281726532b130b37653763276a17672a5b0a4a083a073b2638753b3726172b062653270322130b4a963a8ba765376b276a27632767083b2636072 box11412_11_gram11_run0_eq (run_from_eq row11412Orientation.signs 32 3 0x3276a375a1b421b3b263b321b1a4b4a1b15487a3a183b57351a7b576b3765376a375a1b4b154a183b57365738753b37281726532b132213063a851a7b576537687a3a183a375 box11412_11_gram11_run32_eq (box11412_11_gram11_run64_eq))

private def box11412_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_11_gram11_run64 0 0 6 10 (186681925389812) false).map Grid.toRows)
private def box11412_11_gram11_left : Option (Grid 12) := box11412_11_gram11_leftRows.map Grid.ofRows
private theorem box11412_11_gram11_left_eq : splitChild? row11412Orientation.signs box11412_11_gram11_run64 0 0 6 10 (186681925389812) false = box11412_11_gram11_left := by decide +kernel

private def box11412_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_11_gram11_run64 0 0 6 10 (186681925389812) true).map Grid.toRows)
private def box11412_11_gram11_right : Option (Grid 12) := box11412_11_gram11_rightRows.map Grid.ofRows
private theorem box11412_11_gram11_right_eq : splitChild? row11412Orientation.signs box11412_11_gram11_run64 0 0 6 10 (186681925389812) true = box11412_11_gram11_right := by decide +kernel

private def box11412_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_11_gram11_left.bind (run row11412Orientation.signs 32 0x4031432140212130321042b992b6b27672a5436521b3657364534253654364b143b1a2b132b1b4a14361b2319231b321213064b963a8619893b692b6b37643763276a3754365a1b4b1a491a421b3a18365738172b1326132b4a1b32164ba91ba64b9b4a963a887a682a6ba765376a1b4b1a421b3a183b26381726532b132b4a1b3212130))).map Grid.toRows)
private def box11412_11_gram12_run0 : Option (Grid 12) := box11412_11_gram12_run0Rows.map Grid.ofRows
private theorem box11412_11_gram12_run0_eq : (box11412_11_gram11_left.bind (run row11412Orientation.signs 32 0x4031432140212130321042b992b6b27672a5436521b3657364534253654364b143b1a2b132b1b4a14361b2319231b321213064b963a8619893b692b6b37643763276a3754365a1b4b1a491a421b3a18365738172b1326132b4a1b32164ba91ba64b9b4a963a887a682a6ba765376a1b4b1a421b3a183b26381726532b132b4a1b3212130)) = box11412_11_gram12_run0 := by decide +kernel

private def box11412_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_11_gram12_run0.bind (run row11412Orientation.signs 32 0x4031432140212130321042b992b6b27672a5436521b3657364534253654364b143b1a2b132b1b4a14361b2319231b321213064b963a8619893b692b6b37643763276a375))).map Grid.toRows)
private def box11412_11_gram12_run32 : Option (Grid 12) := box11412_11_gram12_run32Rows.map Grid.ofRows
private theorem box11412_11_gram12_run32_eq : (box11412_11_gram12_run0.bind (run row11412Orientation.signs 32 0x4031432140212130321042b992b6b27672a5436521b3657364534253654364b143b1a2b132b1b4a14361b2319231b321213064b963a8619893b692b6b37643763276a375)) = box11412_11_gram12_run32 := by decide +kernel

private def box11412_11_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_11_gram12_run32.bind (run row11412Orientation.signs 2 0x40314321))).map Grid.toRows)
private def box11412_11_gram12_run64 : Option (Grid 12) := box11412_11_gram12_run64Rows.map Grid.ofRows
private theorem box11412_11_gram12_run64_eq : (box11412_11_gram12_run32.bind (run row11412Orientation.signs 2 0x40314321)) = box11412_11_gram12_run64 := by decide +kernel

private theorem box11412_11_gram12_run : box11412_11_gram11_left.bind (run row11412Orientation.signs 66 0x4031432140212130321042b992b6b27672a5436521b3657364534253654364b143b1a2b132b1b4a14361b2319231b321213064b963a8619893b692b6b37643763276a3754365a1b4b1a491a421b3a18365738172b1326132b4a1b32164ba91ba64b9b4a963a887a682a6ba765376a1b4b1a421b3a183b26381726532b132b4a1b3212130) = box11412_11_gram12_run64 :=
  run_from_eq row11412Orientation.signs 32 34 0x4031432140212130321042b992b6b27672a5436521b3657364534253654364b143b1a2b132b1b4a14361b2319231b321213064b963a8619893b692b6b37643763276a3754365a1b4b1a491a421b3a18365738172b1326132b4a1b32164ba91ba64b9b4a963a887a682a6ba765376a1b4b1a421b3a183b26381726532b132b4a1b3212130 box11412_11_gram12_run0_eq (run_from_eq row11412Orientation.signs 32 2 0x4031432140212130321042b992b6b27672a5436521b3657364534253654364b143b1a2b132b1b4a14361b2319231b321213064b963a8619893b692b6b37643763276a375 box11412_11_gram12_run32_eq (box11412_11_gram12_run64_eq))

def box11412_11_gram12 : Tree 12 := .close 66 0x4031432140212130321042b992b6b27672a5436521b3657364534253654364b143b1a2b132b1b4a14361b2319231b321213064b963a8619893b692b6b37643763276a3754365a1b4b1a491a421b3a18365738172b1326132b4a1b32164ba91ba64b9b4a963a887a682a6ba765376a1b4b1a421b3a183b26381726532b132b4a1b3212130
private theorem box11412_11_gram12_checked : box11412_11_gram12.checkToFrom row11412Orientation.signs (fun _ => false) box11412_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box11412_11_gram12_run (by decide +kernel)

private def box11412_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_11_gram11_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_11_gram13_run0 : Option (Grid 12) := box11412_11_gram13_run0Rows.map Grid.ofRows
private theorem box11412_11_gram13_run0_eq : (box11412_11_gram11_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_11_gram13_run0 := by decide +kernel

private theorem box11412_11_gram13_run : box11412_11_gram11_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_11_gram13_run0 :=
  box11412_11_gram13_run0_eq

def box11412_11_gram13 : Tree 12 := .close 1 0xa076
private theorem box11412_11_gram13_checked : box11412_11_gram13.checkToFrom row11412Orientation.signs (fun _ => false) box11412_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box11412_11_gram13_run (by decide +kernel)

def box11412_11_gram11 : Tree 12 := .split 67 0x3276a375a1b421b3b263b321b1a4b4a1b15487a3a183b57351a7b576b3765376a375a1b4b154a183b57365738753b37281726532b132213063a851a7b576537687a3a183a375b2638753b37281726532b130b37653763276a17672a5b0a4a083a073b2638753b3726172b062653270322130b4a963a8ba765376b276a27632767083b2636072 6 10 (186681925389812) box11412_11_gram12 box11412_11_gram13
private theorem box11412_11_gram11_checked : box11412_11_gram11.checkToFrom row11412Orientation.signs (fun _ => false) box11412_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box11412_11_gram11_run box11412_11_gram11_left_eq box11412_11_gram11_right_eq box11412_11_gram12_checked box11412_11_gram13_checked

private def box11412_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_11_gram10_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_11_gram14_run0 : Option (Grid 12) := box11412_11_gram14_run0Rows.map Grid.ofRows
private theorem box11412_11_gram14_run0_eq : (box11412_11_gram10_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_11_gram14_run0 := by decide +kernel

private theorem box11412_11_gram14_run : box11412_11_gram10_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_11_gram14_run0 :=
  box11412_11_gram14_run0_eq

def box11412_11_gram14 : Tree 12 := .close 1 0xa076
private theorem box11412_11_gram14_checked : box11412_11_gram14.checkToFrom row11412Orientation.signs (fun _ => false) box11412_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box11412_11_gram14_run (by decide +kernel)

def box11412_11_gram10 : Tree 12 := .split 5 0x72a587a396ba82a6a276 6 7 (49519486787506) box11412_11_gram11 box11412_11_gram14
private theorem box11412_11_gram10_checked : box11412_11_gram10.checkToFrom row11412Orientation.signs (fun _ => false) box11412_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box11412_11_gram10_run box11412_11_gram10_left_eq box11412_11_gram10_right_eq box11412_11_gram11_checked box11412_11_gram14_checked

def box11412_11_gram4 : Tree 12 := .split 2 0xa375a376 6 10 (165142736757918) box11412_11_gram5 box11412_11_gram10
private theorem box11412_11_gram4_checked : box11412_11_gram4.checkToFrom row11412Orientation.signs (fun _ => false) box11412_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box11412_11_gram4_run box11412_11_gram4_left_eq box11412_11_gram4_right_eq box11412_11_gram5_checked box11412_11_gram10_checked

def box11412_11_gram0 : Tree 12 := .split 21 0xb3726532603253767632653253766532537632767632653240316130b4a9537632766573b2637653b372 6 10 (122064359494130) box11412_11_gram1 box11412_11_gram4
private theorem box11412_11_gram0_checked : box11412_11_gram0.checkToFrom row11412Orientation.signs (fun _ => false) box11412_11_start = true :=
  Tree.checkToFrom_split_eq box11412_11_gram0_run box11412_11_gram0_left_eq box11412_11_gram0_right_eq box11412_11_gram1_checked box11412_11_gram4_checked

def box11412_11 : CoherenceTree 12 := .box box11412_11_gram0

theorem box11412_11_checked : box11412_11.withAngles row11412Pattern row11412Orientation.signs row11412Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11412Pattern) (s := row11412Orientation.signs) (cuts := row11412Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11412_11_gram0)
    box11412_11_start_eq box11412_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
