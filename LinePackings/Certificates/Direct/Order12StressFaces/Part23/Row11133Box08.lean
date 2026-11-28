module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11133 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11133_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11133Pattern row11133Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box11133_8_start : Option (Grid 12) := box11133_8_startRows.map Grid.ofRows
private theorem box11133_8_start_eq : (some (angleStart row11133Pattern row11133Cuts (206743370393976, 207112806300908))) = box11133_8_start := by decide +kernel

private def box11133_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_start.bind (run row11133Orientation.signs 12 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b5b2a595a75142b042))).map Grid.toRows)
private def box11133_8_gram0_run0 : Option (Grid 12) := box11133_8_gram0_run0Rows.map Grid.ofRows
private theorem box11133_8_gram0_run0_eq : (box11133_8_start.bind (run row11133Orientation.signs 12 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b5b2a595a75142b042)) = box11133_8_gram0_run0 := by decide +kernel

private theorem box11133_8_gram0_run : box11133_8_start.bind (run row11133Orientation.signs 12 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b5b2a595a75142b042) = box11133_8_gram0_run0 :=
  box11133_8_gram0_run0_eq

private def box11133_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram0_run0 0 0 3 6 (113835126252791) false).map Grid.toRows)
private def box11133_8_gram0_left : Option (Grid 12) := box11133_8_gram0_leftRows.map Grid.ofRows
private theorem box11133_8_gram0_left_eq : splitChild? row11133Orientation.signs box11133_8_gram0_run0 0 0 3 6 (113835126252791) false = box11133_8_gram0_left := by decide +kernel

private def box11133_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram0_run0 0 0 3 6 (113835126252791) true).map Grid.toRows)
private def box11133_8_gram0_right : Option (Grid 12) := box11133_8_gram0_rightRows.map Grid.ofRows
private theorem box11133_8_gram0_right_eq : splitChild? row11133Orientation.signs box11133_8_gram0_run0 0 0 3 6 (113835126252791) true = box11133_8_gram0_right := by decide +kernel

private theorem box11133_8_gram1_run : box11133_8_gram0_left.bind (run row11133Orientation.signs 0 0x0) = box11133_8_gram0_left :=
  run_from_zero row11133Orientation.signs 0 box11133_8_gram0_left

private def box11133_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram0_left 0 0 3 4 (102681399283098) false).map Grid.toRows)
private def box11133_8_gram1_left : Option (Grid 12) := box11133_8_gram1_leftRows.map Grid.ofRows
private theorem box11133_8_gram1_left_eq : splitChild? row11133Orientation.signs box11133_8_gram0_left 0 0 3 4 (102681399283098) false = box11133_8_gram1_left := by decide +kernel

private def box11133_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram0_left 0 0 3 4 (102681399283098) true).map Grid.toRows)
private def box11133_8_gram1_right : Option (Grid 12) := box11133_8_gram1_rightRows.map Grid.ofRows
private theorem box11133_8_gram1_right_eq : splitChild? row11133Orientation.signs box11133_8_gram0_left 0 0 3 4 (102681399283098) true = box11133_8_gram1_right := by decide +kernel

private def box11133_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram1_left.bind (run row11133Orientation.signs 2 0x32102140))).map Grid.toRows)
private def box11133_8_gram2_run0 : Option (Grid 12) := box11133_8_gram2_run0Rows.map Grid.ofRows
private theorem box11133_8_gram2_run0_eq : (box11133_8_gram1_left.bind (run row11133Orientation.signs 2 0x32102140)) = box11133_8_gram2_run0 := by decide +kernel

private theorem box11133_8_gram2_run : box11133_8_gram1_left.bind (run row11133Orientation.signs 2 0x32102140) = box11133_8_gram2_run0 :=
  box11133_8_gram2_run0_eq

private def box11133_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram2_run0 0 0 3 6 (68033080325441) false).map Grid.toRows)
private def box11133_8_gram2_left : Option (Grid 12) := box11133_8_gram2_leftRows.map Grid.ofRows
private theorem box11133_8_gram2_left_eq : splitChild? row11133Orientation.signs box11133_8_gram2_run0 0 0 3 6 (68033080325441) false = box11133_8_gram2_left := by decide +kernel

private def box11133_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram2_run0 0 0 3 6 (68033080325441) true).map Grid.toRows)
private def box11133_8_gram2_right : Option (Grid 12) := box11133_8_gram2_rightRows.map Grid.ofRows
private theorem box11133_8_gram2_right_eq : splitChild? row11133Orientation.signs box11133_8_gram2_run0 0 0 3 6 (68033080325441) true = box11133_8_gram2_right := by decide +kernel

private theorem box11133_8_gram3_run : box11133_8_gram2_left.bind (run row11133Orientation.signs 0 0x0) = box11133_8_gram2_left :=
  run_from_zero row11133Orientation.signs 0 box11133_8_gram2_left

private def box11133_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram2_left 0 0 3 4 (62456216840595) false).map Grid.toRows)
private def box11133_8_gram3_left : Option (Grid 12) := box11133_8_gram3_leftRows.map Grid.ofRows
private theorem box11133_8_gram3_left_eq : splitChild? row11133Orientation.signs box11133_8_gram2_left 0 0 3 4 (62456216840595) false = box11133_8_gram3_left := by decide +kernel

private def box11133_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram2_left 0 0 3 4 (62456216840595) true).map Grid.toRows)
private def box11133_8_gram3_right : Option (Grid 12) := box11133_8_gram3_rightRows.map Grid.ofRows
private theorem box11133_8_gram3_right_eq : splitChild? row11133Orientation.signs box11133_8_gram2_left 0 0 3 4 (62456216840595) true = box11133_8_gram3_right := by decide +kernel

private def box11133_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram3_left.bind (run row11133Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11133_8_gram4_run0 : Option (Grid 12) := box11133_8_gram4_run0Rows.map Grid.ofRows
private theorem box11133_8_gram4_run0_eq : (box11133_8_gram3_left.bind (run row11133Orientation.signs 2 0x32404031)) = box11133_8_gram4_run0 := by decide +kernel

private theorem box11133_8_gram4_run : box11133_8_gram3_left.bind (run row11133Orientation.signs 2 0x32404031) = box11133_8_gram4_run0 :=
  box11133_8_gram4_run0_eq

private def box11133_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram4_run0 0 0 3 6 (45132057361766) false).map Grid.toRows)
private def box11133_8_gram4_left : Option (Grid 12) := box11133_8_gram4_leftRows.map Grid.ofRows
private theorem box11133_8_gram4_left_eq : splitChild? row11133Orientation.signs box11133_8_gram4_run0 0 0 3 6 (45132057361766) false = box11133_8_gram4_left := by decide +kernel

private def box11133_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram4_run0 0 0 3 6 (45132057361766) true).map Grid.toRows)
private def box11133_8_gram4_right : Option (Grid 12) := box11133_8_gram4_rightRows.map Grid.ofRows
private theorem box11133_8_gram4_right_eq : splitChild? row11133Orientation.signs box11133_8_gram4_run0 0 0 3 6 (45132057361766) true = box11133_8_gram4_right := by decide +kernel

private def box11133_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram4_left.bind (run row11133Orientation.signs 32 0xb19691b461b4b694b194b983b183b64391438143b9a2b342b14292412130321093b892b6a2b5b2a532b484b3b9834263b1632163b643b243b652b34221303210a2b5b2a542632163b24321303210a2b542632163b243914332602140b3989364406360326031))).map Grid.toRows)
private def box11133_8_gram5_run0 : Option (Grid 12) := box11133_8_gram5_run0Rows.map Grid.ofRows
private theorem box11133_8_gram5_run0_eq : (box11133_8_gram4_left.bind (run row11133Orientation.signs 32 0xb19691b461b4b694b194b983b183b64391438143b9a2b342b14292412130321093b892b6a2b5b2a532b484b3b9834263b1632163b643b243b652b34221303210a2b5b2a542632163b24321303210a2b542632163b243914332602140b3989364406360326031)) = box11133_8_gram5_run0 := by decide +kernel

private def box11133_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram5_run0.bind (run row11133Orientation.signs 19 0xb19691b461b4b694b194b983b183b64391438143b9a2b342b14292412130321093b892b6a2b5))).map Grid.toRows)
private def box11133_8_gram5_run32 : Option (Grid 12) := box11133_8_gram5_run32Rows.map Grid.ofRows
private theorem box11133_8_gram5_run32_eq : (box11133_8_gram5_run0.bind (run row11133Orientation.signs 19 0xb19691b461b4b694b194b983b183b64391438143b9a2b342b14292412130321093b892b6a2b5)) = box11133_8_gram5_run32 := by decide +kernel

private theorem box11133_8_gram5_run : box11133_8_gram4_left.bind (run row11133Orientation.signs 51 0xb19691b461b4b694b194b983b183b64391438143b9a2b342b14292412130321093b892b6a2b5b2a532b484b3b9834263b1632163b643b243b652b34221303210a2b5b2a542632163b24321303210a2b542632163b243914332602140b3989364406360326031) = box11133_8_gram5_run32 :=
  run_from_eq row11133Orientation.signs 32 19 0xb19691b461b4b694b194b983b183b64391438143b9a2b342b14292412130321093b892b6a2b5b2a532b484b3b9834263b1632163b643b243b652b34221303210a2b5b2a542632163b24321303210a2b542632163b243914332602140b3989364406360326031 box11133_8_gram5_run0_eq (box11133_8_gram5_run32_eq)

def box11133_8_gram5 : Tree 12 := .close 51 0xb19691b461b4b694b194b983b183b64391438143b9a2b342b14292412130321093b892b6a2b5b2a532b484b3b9834263b1632163b643b243b652b34221303210a2b5b2a542632163b24321303210a2b542632163b243914332602140b3989364406360326031
private theorem box11133_8_gram5_checked : box11133_8_gram5.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box11133_8_gram5_run (by decide +kernel)

private theorem box11133_8_gram6_run : box11133_8_gram4_right.bind (run row11133Orientation.signs 0 0x0) = box11133_8_gram4_right :=
  run_from_zero row11133Orientation.signs 0 box11133_8_gram4_right

private def box11133_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram4_right 0 0 3 4 (42343625619343) false).map Grid.toRows)
private def box11133_8_gram6_left : Option (Grid 12) := box11133_8_gram6_leftRows.map Grid.ofRows
private theorem box11133_8_gram6_left_eq : splitChild? row11133Orientation.signs box11133_8_gram4_right 0 0 3 4 (42343625619343) false = box11133_8_gram6_left := by decide +kernel

private def box11133_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram4_right 0 0 3 4 (42343625619343) true).map Grid.toRows)
private def box11133_8_gram6_right : Option (Grid 12) := box11133_8_gram6_rightRows.map Grid.ofRows
private theorem box11133_8_gram6_right_eq : splitChild? row11133Orientation.signs box11133_8_gram4_right 0 0 3 4 (42343625619343) true = box11133_8_gram6_right := by decide +kernel

private def box11133_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram6_left.bind (run row11133Orientation.signs 7 0x632032b4b38484936031b3989364))).map Grid.toRows)
private def box11133_8_gram7_run0 : Option (Grid 12) := box11133_8_gram7_run0Rows.map Grid.ofRows
private theorem box11133_8_gram7_run0_eq : (box11133_8_gram6_left.bind (run row11133Orientation.signs 7 0x632032b4b38484936031b3989364)) = box11133_8_gram7_run0 := by decide +kernel

private theorem box11133_8_gram7_run : box11133_8_gram6_left.bind (run row11133Orientation.signs 7 0x632032b4b38484936031b3989364) = box11133_8_gram7_run0 :=
  box11133_8_gram7_run0_eq

def box11133_8_gram7 : Tree 12 := .close 7 0x632032b4b38484936031b3989364
private theorem box11133_8_gram7_checked : box11133_8_gram7.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box11133_8_gram7_run (by decide +kernel)

private def box11133_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram6_right.bind (run row11133Orientation.signs 16 0x409890b4b094b08484b38493b983b943b0439043b3423240b398936490414031))).map Grid.toRows)
private def box11133_8_gram8_run0 : Option (Grid 12) := box11133_8_gram8_run0Rows.map Grid.ofRows
private theorem box11133_8_gram8_run0_eq : (box11133_8_gram6_right.bind (run row11133Orientation.signs 16 0x409890b4b094b08484b38493b983b943b0439043b3423240b398936490414031)) = box11133_8_gram8_run0 := by decide +kernel

private theorem box11133_8_gram8_run : box11133_8_gram6_right.bind (run row11133Orientation.signs 16 0x409890b4b094b08484b38493b983b943b0439043b3423240b398936490414031) = box11133_8_gram8_run0 :=
  box11133_8_gram8_run0_eq

def box11133_8_gram8 : Tree 12 := .close 16 0x409890b4b094b08484b38493b983b943b0439043b3423240b398936490414031
private theorem box11133_8_gram8_checked : box11133_8_gram8.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box11133_8_gram8_run (by decide +kernel)

def box11133_8_gram6 : Tree 12 := .split 0 0x0 3 4 (42343625619343) box11133_8_gram7 box11133_8_gram8
private theorem box11133_8_gram6_checked : box11133_8_gram6.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box11133_8_gram6_run box11133_8_gram6_left_eq box11133_8_gram6_right_eq box11133_8_gram7_checked box11133_8_gram8_checked

def box11133_8_gram4 : Tree 12 := .split 2 0x32404031 3 6 (45132057361766) box11133_8_gram5 box11133_8_gram6
private theorem box11133_8_gram4_checked : box11133_8_gram4.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box11133_8_gram4_run box11133_8_gram4_left_eq box11133_8_gram4_right_eq box11133_8_gram5_checked box11133_8_gram6_checked

private def box11133_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram3_right.bind (run row11133Orientation.signs 5 0xb043b3423240a3424031))).map Grid.toRows)
private def box11133_8_gram9_run0 : Option (Grid 12) := box11133_8_gram9_run0Rows.map Grid.ofRows
private theorem box11133_8_gram9_run0_eq : (box11133_8_gram3_right.bind (run row11133Orientation.signs 5 0xb043b3423240a3424031)) = box11133_8_gram9_run0 := by decide +kernel

private theorem box11133_8_gram9_run : box11133_8_gram3_right.bind (run row11133Orientation.signs 5 0xb043b3423240a3424031) = box11133_8_gram9_run0 :=
  box11133_8_gram9_run0_eq

private def box11133_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram9_run0 0 0 3 6 (45132057361766) false).map Grid.toRows)
private def box11133_8_gram9_left : Option (Grid 12) := box11133_8_gram9_leftRows.map Grid.ofRows
private theorem box11133_8_gram9_left_eq : splitChild? row11133Orientation.signs box11133_8_gram9_run0 0 0 3 6 (45132057361766) false = box11133_8_gram9_left := by decide +kernel

private def box11133_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram9_run0 0 0 3 6 (45132057361766) true).map Grid.toRows)
private def box11133_8_gram9_right : Option (Grid 12) := box11133_8_gram9_rightRows.map Grid.ofRows
private theorem box11133_8_gram9_right_eq : splitChild? row11133Orientation.signs box11133_8_gram9_run0 0 0 3 6 (45132057361766) true = box11133_8_gram9_right := by decide +kernel

private def box11133_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram9_left.bind (run row11133Orientation.signs 16 0x439884b0b043b342b042b2a5a2b5b073b243b342b398b2a59364a27372637063))).map Grid.toRows)
private def box11133_8_gram10_run0 : Option (Grid 12) := box11133_8_gram10_run0Rows.map Grid.ofRows
private theorem box11133_8_gram10_run0_eq : (box11133_8_gram9_left.bind (run row11133Orientation.signs 16 0x439884b0b043b342b042b2a5a2b5b073b243b342b398b2a59364a27372637063)) = box11133_8_gram10_run0 := by decide +kernel

private theorem box11133_8_gram10_run : box11133_8_gram9_left.bind (run row11133Orientation.signs 16 0x439884b0b043b342b042b2a5a2b5b073b243b342b398b2a59364a27372637063) = box11133_8_gram10_run0 :=
  box11133_8_gram10_run0_eq

def box11133_8_gram10 : Tree 12 := .close 16 0x439884b0b043b342b042b2a5a2b5b073b243b342b398b2a59364a27372637063
private theorem box11133_8_gram10_checked : box11133_8_gram10.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box11133_8_gram10_run (by decide +kernel)

private theorem box11133_8_gram11_run : box11133_8_gram9_right.bind (run row11133Orientation.signs 0 0x0) = box11133_8_gram9_right :=
  run_from_zero row11133Orientation.signs 0 box11133_8_gram9_right

private def box11133_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram9_right 0 0 3 4 (82568808061846) false).map Grid.toRows)
private def box11133_8_gram11_left : Option (Grid 12) := box11133_8_gram11_leftRows.map Grid.ofRows
private theorem box11133_8_gram11_left_eq : splitChild? row11133Orientation.signs box11133_8_gram9_right 0 0 3 4 (82568808061846) false = box11133_8_gram11_left := by decide +kernel

private def box11133_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram9_right 0 0 3 4 (82568808061846) true).map Grid.toRows)
private def box11133_8_gram11_right : Option (Grid 12) := box11133_8_gram11_rightRows.map Grid.ofRows
private theorem box11133_8_gram11_right_eq : splitChild? row11133Orientation.signs box11133_8_gram9_right 0 0 3 4 (82568808061846) true = box11133_8_gram11_right := by decide +kernel

private def box11133_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram11_left.bind (run row11133Orientation.signs 24 0xa253a243a3b25362a3426532b24053bab398a2b5b2a5b943b243b0435362b3423240b398a2b593644263b24340313240))).map Grid.toRows)
private def box11133_8_gram12_run0 : Option (Grid 12) := box11133_8_gram12_run0Rows.map Grid.ofRows
private theorem box11133_8_gram12_run0_eq : (box11133_8_gram11_left.bind (run row11133Orientation.signs 24 0xa253a243a3b25362a3426532b24053bab398a2b5b2a5b943b243b0435362b3423240b398a2b593644263b24340313240)) = box11133_8_gram12_run0 := by decide +kernel

private theorem box11133_8_gram12_run : box11133_8_gram11_left.bind (run row11133Orientation.signs 24 0xa253a243a3b25362a3426532b24053bab398a2b5b2a5b943b243b0435362b3423240b398a2b593644263b24340313240) = box11133_8_gram12_run0 :=
  box11133_8_gram12_run0_eq

def box11133_8_gram12 : Tree 12 := .close 24 0xa253a243a3b25362a3426532b24053bab398a2b5b2a5b943b243b0435362b3423240b398a2b593644263b24340313240
private theorem box11133_8_gram12_checked : box11133_8_gram12.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box11133_8_gram12_run (by decide +kernel)

private def box11133_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram11_right.bind (run row11133Orientation.signs 28 0xa2b3b253a25353bab398b9a75362b742b342653274323240743053a7b2a59364a263726342637063a643654360435362a342603240313240))).map Grid.toRows)
private def box11133_8_gram13_run0 : Option (Grid 12) := box11133_8_gram13_run0Rows.map Grid.ofRows
private theorem box11133_8_gram13_run0_eq : (box11133_8_gram11_right.bind (run row11133Orientation.signs 28 0xa2b3b253a25353bab398b9a75362b742b342653274323240743053a7b2a59364a263726342637063a643654360435362a342603240313240)) = box11133_8_gram13_run0 := by decide +kernel

private theorem box11133_8_gram13_run : box11133_8_gram11_right.bind (run row11133Orientation.signs 28 0xa2b3b253a25353bab398b9a75362b742b342653274323240743053a7b2a59364a263726342637063a643654360435362a342603240313240) = box11133_8_gram13_run0 :=
  box11133_8_gram13_run0_eq

def box11133_8_gram13 : Tree 12 := .close 28 0xa2b3b253a25353bab398b9a75362b742b342653274323240743053a7b2a59364a263726342637063a643654360435362a342603240313240
private theorem box11133_8_gram13_checked : box11133_8_gram13.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box11133_8_gram13_run (by decide +kernel)

def box11133_8_gram11 : Tree 12 := .split 0 0x0 3 4 (82568808061846) box11133_8_gram12 box11133_8_gram13
private theorem box11133_8_gram11_checked : box11133_8_gram11.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box11133_8_gram11_run box11133_8_gram11_left_eq box11133_8_gram11_right_eq box11133_8_gram12_checked box11133_8_gram13_checked

def box11133_8_gram9 : Tree 12 := .split 5 0xb043b3423240a3424031 3 6 (45132057361766) box11133_8_gram10 box11133_8_gram11
private theorem box11133_8_gram9_checked : box11133_8_gram9.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box11133_8_gram9_run box11133_8_gram9_left_eq box11133_8_gram9_right_eq box11133_8_gram10_checked box11133_8_gram11_checked

def box11133_8_gram3 : Tree 12 := .split 0 0x0 3 4 (62456216840595) box11133_8_gram4 box11133_8_gram9
private theorem box11133_8_gram3_checked : box11133_8_gram3.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box11133_8_gram3_run box11133_8_gram3_left_eq box11133_8_gram3_right_eq box11133_8_gram4_checked box11133_8_gram9_checked

private theorem box11133_8_gram14_run : box11133_8_gram2_right.bind (run row11133Orientation.signs 0 0x0) = box11133_8_gram2_right :=
  run_from_zero row11133Orientation.signs 0 box11133_8_gram2_right

private def box11133_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram2_right 0 0 3 4 (62456216840595) false).map Grid.toRows)
private def box11133_8_gram14_left : Option (Grid 12) := box11133_8_gram14_leftRows.map Grid.ofRows
private theorem box11133_8_gram14_left_eq : splitChild? row11133Orientation.signs box11133_8_gram2_right 0 0 3 4 (62456216840595) false = box11133_8_gram14_left := by decide +kernel

private def box11133_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram2_right 0 0 3 4 (62456216840595) true).map Grid.toRows)
private def box11133_8_gram14_right : Option (Grid 12) := box11133_8_gram14_rightRows.map Grid.ofRows
private theorem box11133_8_gram14_right_eq : splitChild? row11133Orientation.signs box11133_8_gram2_right 0 0 3 4 (62456216840595) true = box11133_8_gram14_right := by decide +kernel

private theorem box11133_8_gram15_run : box11133_8_gram14_left.bind (run row11133Orientation.signs 0 0x0) = box11133_8_gram14_left :=
  run_from_zero row11133Orientation.signs 0 box11133_8_gram14_left

private def box11133_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram14_left 0 0 3 6 (90934103289116) false).map Grid.toRows)
private def box11133_8_gram15_left : Option (Grid 12) := box11133_8_gram15_leftRows.map Grid.ofRows
private theorem box11133_8_gram15_left_eq : splitChild? row11133Orientation.signs box11133_8_gram14_left 0 0 3 6 (90934103289116) false = box11133_8_gram15_left := by decide +kernel

private def box11133_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram14_left 0 0 3 6 (90934103289116) true).map Grid.toRows)
private def box11133_8_gram15_right : Option (Grid 12) := box11133_8_gram15_rightRows.map Grid.ofRows
private theorem box11133_8_gram15_right_eq : splitChild? row11133Orientation.signs box11133_8_gram14_left 0 0 3 6 (90934103289116) true = box11133_8_gram15_right := by decide +kernel

private theorem box11133_8_gram16_run : box11133_8_gram15_left.bind (run row11133Orientation.signs 0 0x0) = box11133_8_gram15_left :=
  run_from_zero row11133Orientation.signs 0 box11133_8_gram15_left

private def box11133_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram15_left 0 0 3 4 (42343625619343) false).map Grid.toRows)
private def box11133_8_gram16_left : Option (Grid 12) := box11133_8_gram16_leftRows.map Grid.ofRows
private theorem box11133_8_gram16_left_eq : splitChild? row11133Orientation.signs box11133_8_gram15_left 0 0 3 4 (42343625619343) false = box11133_8_gram16_left := by decide +kernel

private def box11133_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram15_left 0 0 3 4 (42343625619343) true).map Grid.toRows)
private def box11133_8_gram16_right : Option (Grid 12) := box11133_8_gram16_rightRows.map Grid.ofRows
private theorem box11133_8_gram16_right_eq : splitChild? row11133Orientation.signs box11133_8_gram15_left 0 0 3 4 (42343625619343) true = box11133_8_gram16_right := by decide +kernel

private def box11133_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram16_left.bind (run row11133Orientation.signs 17 0xb43232612130b398b2a532b4b943b398a2b5b943b243b398b943b342324093644031))).map Grid.toRows)
private def box11133_8_gram17_run0 : Option (Grid 12) := box11133_8_gram17_run0Rows.map Grid.ofRows
private theorem box11133_8_gram17_run0_eq : (box11133_8_gram16_left.bind (run row11133Orientation.signs 17 0xb43232612130b398b2a532b4b943b398a2b5b943b243b398b943b342324093644031)) = box11133_8_gram17_run0 := by decide +kernel

private theorem box11133_8_gram17_run : box11133_8_gram16_left.bind (run row11133Orientation.signs 17 0xb43232612130b398b2a532b4b943b398a2b5b943b243b398b943b342324093644031) = box11133_8_gram17_run0 :=
  box11133_8_gram17_run0_eq

def box11133_8_gram17 : Tree 12 := .close 17 0xb43232612130b398b2a532b4b943b398a2b5b943b243b398b943b342324093644031
private theorem box11133_8_gram17_checked : box11133_8_gram17.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box11133_8_gram17_run (by decide +kernel)

private def box11133_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram16_right.bind (run row11133Orientation.signs 17 0xb08484b384938043b342b042324093b8b39884934263b943b043b342324093644031))).map Grid.toRows)
private def box11133_8_gram18_run0 : Option (Grid 12) := box11133_8_gram18_run0Rows.map Grid.ofRows
private theorem box11133_8_gram18_run0_eq : (box11133_8_gram16_right.bind (run row11133Orientation.signs 17 0xb08484b384938043b342b042324093b8b39884934263b943b043b342324093644031)) = box11133_8_gram18_run0 := by decide +kernel

private theorem box11133_8_gram18_run : box11133_8_gram16_right.bind (run row11133Orientation.signs 17 0xb08484b384938043b342b042324093b8b39884934263b943b043b342324093644031) = box11133_8_gram18_run0 :=
  box11133_8_gram18_run0_eq

def box11133_8_gram18 : Tree 12 := .close 17 0xb08484b384938043b342b042324093b8b39884934263b943b043b342324093644031
private theorem box11133_8_gram18_checked : box11133_8_gram18.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box11133_8_gram18_run (by decide +kernel)

def box11133_8_gram16 : Tree 12 := .split 0 0x0 3 4 (42343625619343) box11133_8_gram17 box11133_8_gram18
private theorem box11133_8_gram16_checked : box11133_8_gram16.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box11133_8_gram16_run box11133_8_gram16_left_eq box11133_8_gram16_right_eq box11133_8_gram17_checked box11133_8_gram18_checked

private def box11133_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram15_right.bind (run row11133Orientation.signs 1 0xa643))).map Grid.toRows)
private def box11133_8_gram19_run0 : Option (Grid 12) := box11133_8_gram19_run0Rows.map Grid.ofRows
private theorem box11133_8_gram19_run0_eq : (box11133_8_gram15_right.bind (run row11133Orientation.signs 1 0xa643)) = box11133_8_gram19_run0 := by decide +kernel

private theorem box11133_8_gram19_run : box11133_8_gram15_right.bind (run row11133Orientation.signs 1 0xa643) = box11133_8_gram19_run0 :=
  box11133_8_gram19_run0_eq

private def box11133_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram19_run0 0 0 3 4 (42343625619343) false).map Grid.toRows)
private def box11133_8_gram19_left : Option (Grid 12) := box11133_8_gram19_leftRows.map Grid.ofRows
private theorem box11133_8_gram19_left_eq : splitChild? row11133Orientation.signs box11133_8_gram19_run0 0 0 3 4 (42343625619343) false = box11133_8_gram19_left := by decide +kernel

private def box11133_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram19_run0 0 0 3 4 (42343625619343) true).map Grid.toRows)
private def box11133_8_gram19_right : Option (Grid 12) := box11133_8_gram19_rightRows.map Grid.ofRows
private theorem box11133_8_gram19_right_eq : splitChild? row11133Orientation.signs box11133_8_gram19_run0 0 0 3 4 (42343625619343) true = box11133_8_gram19_right := by decide +kernel

private def box11133_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram19_left.bind (run row11133Orientation.signs 5 0xb943b342324093644031))).map Grid.toRows)
private def box11133_8_gram20_run0 : Option (Grid 12) := box11133_8_gram20_run0Rows.map Grid.ofRows
private theorem box11133_8_gram20_run0_eq : (box11133_8_gram19_left.bind (run row11133Orientation.signs 5 0xb943b342324093644031)) = box11133_8_gram20_run0 := by decide +kernel

private theorem box11133_8_gram20_run : box11133_8_gram19_left.bind (run row11133Orientation.signs 5 0xb943b342324093644031) = box11133_8_gram20_run0 :=
  box11133_8_gram20_run0_eq

private def box11133_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram20_run0 0 0 3 6 (102384614770953) false).map Grid.toRows)
private def box11133_8_gram20_left : Option (Grid 12) := box11133_8_gram20_leftRows.map Grid.ofRows
private theorem box11133_8_gram20_left_eq : splitChild? row11133Orientation.signs box11133_8_gram20_run0 0 0 3 6 (102384614770953) false = box11133_8_gram20_left := by decide +kernel

private def box11133_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram20_run0 0 0 3 6 (102384614770953) true).map Grid.toRows)
private def box11133_8_gram20_right : Option (Grid 12) := box11133_8_gram20_rightRows.map Grid.ofRows
private theorem box11133_8_gram20_right_eq : splitChild? row11133Orientation.signs box11133_8_gram20_run0 0 0 3 6 (102384614770953) true = box11133_8_gram20_right := by decide +kernel

private def box11133_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram20_left.bind (run row11133Orientation.signs 26 0xa3b2a372a342726132612130b398a2b5b2a532b4b3847163b943b243b398a376a2b5a67484937463b943b2437432b39893647263))).map Grid.toRows)
private def box11133_8_gram21_run0 : Option (Grid 12) := box11133_8_gram21_run0Rows.map Grid.ofRows
private theorem box11133_8_gram21_run0_eq : (box11133_8_gram20_left.bind (run row11133Orientation.signs 26 0xa3b2a372a342726132612130b398a2b5b2a532b4b3847163b943b243b398a376a2b5a67484937463b943b2437432b39893647263)) = box11133_8_gram21_run0 := by decide +kernel

private theorem box11133_8_gram21_run : box11133_8_gram20_left.bind (run row11133Orientation.signs 26 0xa3b2a372a342726132612130b398a2b5b2a532b4b3847163b943b243b398a376a2b5a67484937463b943b2437432b39893647263) = box11133_8_gram21_run0 :=
  box11133_8_gram21_run0_eq

def box11133_8_gram21 : Tree 12 := .close 26 0xa3b2a372a342726132612130b398a2b5b2a532b4b3847163b943b243b398a376a2b5a67484937463b943b2437432b39893647263
private theorem box11133_8_gram21_checked : box11133_8_gram21.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box11133_8_gram21_run (by decide +kernel)

private def box11133_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram20_right.bind (run row11133Orientation.signs 30 0xb2a5a26442a3a673a643b243a3b2b342a34232bab398a2b5b2a5b943b243b342b398a2b5b2a5b943b243b398a2b5b943b243b398b943a397a3769364))).map Grid.toRows)
private def box11133_8_gram22_run0 : Option (Grid 12) := box11133_8_gram22_run0Rows.map Grid.ofRows
private theorem box11133_8_gram22_run0_eq : (box11133_8_gram20_right.bind (run row11133Orientation.signs 30 0xb2a5a26442a3a673a643b243a3b2b342a34232bab398a2b5b2a5b943b243b342b398a2b5b2a5b943b243b398a2b5b943b243b398b943a397a3769364)) = box11133_8_gram22_run0 := by decide +kernel

private theorem box11133_8_gram22_run : box11133_8_gram20_right.bind (run row11133Orientation.signs 30 0xb2a5a26442a3a673a643b243a3b2b342a34232bab398a2b5b2a5b943b243b342b398a2b5b2a5b943b243b398a2b5b943b243b398b943a397a3769364) = box11133_8_gram22_run0 :=
  box11133_8_gram22_run0_eq

def box11133_8_gram22 : Tree 12 := .close 30 0xb2a5a26442a3a673a643b243a3b2b342a34232bab398a2b5b2a5b943b243b342b398a2b5b2a5b943b243b398a2b5b943b243b398b943a397a3769364
private theorem box11133_8_gram22_checked : box11133_8_gram22.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box11133_8_gram22_run (by decide +kernel)

def box11133_8_gram20 : Tree 12 := .split 5 0xb943b342324093644031 3 6 (102384614770953) box11133_8_gram21 box11133_8_gram22
private theorem box11133_8_gram20_checked : box11133_8_gram20.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box11133_8_gram20_run box11133_8_gram20_left_eq box11133_8_gram20_right_eq box11133_8_gram21_checked box11133_8_gram22_checked

private def box11133_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram19_right.bind (run row11133Orientation.signs 18 0xb398b9a793a7a9649764a673a64374a2a372b742b342a3427432a2b57263b24332404031))).map Grid.toRows)
private def box11133_8_gram23_run0 : Option (Grid 12) := box11133_8_gram23_run0Rows.map Grid.ofRows
private theorem box11133_8_gram23_run0_eq : (box11133_8_gram19_right.bind (run row11133Orientation.signs 18 0xb398b9a793a7a9649764a673a64374a2a372b742b342a3427432a2b57263b24332404031)) = box11133_8_gram23_run0 := by decide +kernel

private theorem box11133_8_gram23_run : box11133_8_gram19_right.bind (run row11133Orientation.signs 18 0xb398b9a793a7a9649764a673a64374a2a372b742b342a3427432a2b57263b24332404031) = box11133_8_gram23_run0 :=
  box11133_8_gram23_run0_eq

def box11133_8_gram23 : Tree 12 := .close 18 0xb398b9a793a7a9649764a673a64374a2a372b742b342a3427432a2b57263b24332404031
private theorem box11133_8_gram23_checked : box11133_8_gram23.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box11133_8_gram23_run (by decide +kernel)

def box11133_8_gram19 : Tree 12 := .split 1 0xa643 3 4 (42343625619343) box11133_8_gram20 box11133_8_gram23
private theorem box11133_8_gram19_checked : box11133_8_gram19.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box11133_8_gram19_run box11133_8_gram19_left_eq box11133_8_gram19_right_eq box11133_8_gram20_checked box11133_8_gram23_checked

def box11133_8_gram15 : Tree 12 := .split 0 0x0 3 6 (90934103289116) box11133_8_gram16 box11133_8_gram19
private theorem box11133_8_gram15_checked : box11133_8_gram15.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box11133_8_gram15_run box11133_8_gram15_left_eq box11133_8_gram15_right_eq box11133_8_gram16_checked box11133_8_gram19_checked

private def box11133_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram14_right.bind (run row11133Orientation.signs 8 0x324042639243b043b342324093644031))).map Grid.toRows)
private def box11133_8_gram24_run0 : Option (Grid 12) := box11133_8_gram24_run0Rows.map Grid.ofRows
private theorem box11133_8_gram24_run0_eq : (box11133_8_gram14_right.bind (run row11133Orientation.signs 8 0x324042639243b043b342324093644031)) = box11133_8_gram24_run0 := by decide +kernel

private theorem box11133_8_gram24_run : box11133_8_gram14_right.bind (run row11133Orientation.signs 8 0x324042639243b043b342324093644031) = box11133_8_gram24_run0 :=
  box11133_8_gram24_run0_eq

private def box11133_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram24_run0 0 0 3 6 (90934103289116) false).map Grid.toRows)
private def box11133_8_gram24_left : Option (Grid 12) := box11133_8_gram24_leftRows.map Grid.ofRows
private theorem box11133_8_gram24_left_eq : splitChild? row11133Orientation.signs box11133_8_gram24_run0 0 0 3 6 (90934103289116) false = box11133_8_gram24_left := by decide +kernel

private def box11133_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram24_run0 0 0 3 6 (90934103289116) true).map Grid.toRows)
private def box11133_8_gram24_right : Option (Grid 12) := box11133_8_gram24_rightRows.map Grid.ofRows
private theorem box11133_8_gram24_right_eq : splitChild? row11133Orientation.signs box11133_8_gram24_run0 0 0 3 6 (90934103289116) true = box11133_8_gram24_right := by decide +kernel

private def box11133_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram24_left.bind (run row11133Orientation.signs 32 0x40b8b098b9a78496b7a5869475638043b042653284b084905376b2a5b0438043653284b08490b398b9a75376a2b5b983b073b2438043936253629062b742b042604265328490743053ba93b8b398b9a7926472634263706390437462936253629062b742b342a34274326032324074309264726342637063654353626031))).map Grid.toRows)
private def box11133_8_gram25_run0 : Option (Grid 12) := box11133_8_gram25_run0Rows.map Grid.ofRows
private theorem box11133_8_gram25_run0_eq : (box11133_8_gram24_left.bind (run row11133Orientation.signs 32 0x40b8b098b9a78496b7a5869475638043b042653284b084905376b2a5b0438043653284b08490b398b9a75376a2b5b983b073b2438043936253629062b742b042604265328490743053ba93b8b398b9a7926472634263706390437462936253629062b742b342a34274326032324074309264726342637063654353626031)) = box11133_8_gram25_run0 := by decide +kernel

private def box11133_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram25_run0.bind (run row11133Orientation.signs 31 0x40b8b098b9a78496b7a5869475638043b042653284b084905376b2a5b0438043653284b08490b398b9a75376a2b5b983b073b2438043936253629062b742))).map Grid.toRows)
private def box11133_8_gram25_run32 : Option (Grid 12) := box11133_8_gram25_run32Rows.map Grid.ofRows
private theorem box11133_8_gram25_run32_eq : (box11133_8_gram25_run0.bind (run row11133Orientation.signs 31 0x40b8b098b9a78496b7a5869475638043b042653284b084905376b2a5b0438043653284b08490b398b9a75376a2b5b983b073b2438043936253629062b742)) = box11133_8_gram25_run32 := by decide +kernel

private theorem box11133_8_gram25_run : box11133_8_gram24_left.bind (run row11133Orientation.signs 63 0x40b8b098b9a78496b7a5869475638043b042653284b084905376b2a5b0438043653284b08490b398b9a75376a2b5b983b073b2438043936253629062b742b042604265328490743053ba93b8b398b9a7926472634263706390437462936253629062b742b342a34274326032324074309264726342637063654353626031) = box11133_8_gram25_run32 :=
  run_from_eq row11133Orientation.signs 32 31 0x40b8b098b9a78496b7a5869475638043b042653284b084905376b2a5b0438043653284b08490b398b9a75376a2b5b983b073b2438043936253629062b742b042604265328490743053ba93b8b398b9a7926472634263706390437462936253629062b742b342a34274326032324074309264726342637063654353626031 box11133_8_gram25_run0_eq (box11133_8_gram25_run32_eq)

def box11133_8_gram25 : Tree 12 := .close 63 0x40b8b098b9a78496b7a5869475638043b042653284b084905376b2a5b0438043653284b08490b398b9a75376a2b5b983b073b2438043936253629062b742b042604265328490743053ba93b8b398b9a7926472634263706390437462936253629062b742b342a34274326032324074309264726342637063654353626031
private theorem box11133_8_gram25_checked : box11133_8_gram25.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box11133_8_gram25_run (by decide +kernel)

private def box11133_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram24_right.bind (run row11133Orientation.signs 4 0x3120326421434362))).map Grid.toRows)
private def box11133_8_gram26_run0 : Option (Grid 12) := box11133_8_gram26_run0Rows.map Grid.ofRows
private theorem box11133_8_gram26_run0_eq : (box11133_8_gram24_right.bind (run row11133Orientation.signs 4 0x3120326421434362)) = box11133_8_gram26_run0 := by decide +kernel

private theorem box11133_8_gram26_run : box11133_8_gram24_right.bind (run row11133Orientation.signs 4 0x3120326421434362) = box11133_8_gram26_run0 :=
  box11133_8_gram26_run0_eq

def box11133_8_gram26 : Tree 12 := .close 4 0x3120326421434362
private theorem box11133_8_gram26_checked : box11133_8_gram26.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box11133_8_gram26_run (by decide +kernel)

def box11133_8_gram24 : Tree 12 := .split 8 0x324042639243b043b342324093644031 3 6 (90934103289116) box11133_8_gram25 box11133_8_gram26
private theorem box11133_8_gram24_checked : box11133_8_gram24.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box11133_8_gram24_run box11133_8_gram24_left_eq box11133_8_gram24_right_eq box11133_8_gram25_checked box11133_8_gram26_checked

def box11133_8_gram14 : Tree 12 := .split 0 0x0 3 4 (62456216840595) box11133_8_gram15 box11133_8_gram24
private theorem box11133_8_gram14_checked : box11133_8_gram14.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box11133_8_gram14_run box11133_8_gram14_left_eq box11133_8_gram14_right_eq box11133_8_gram15_checked box11133_8_gram24_checked

def box11133_8_gram2 : Tree 12 := .split 2 0x32102140 3 6 (68033080325441) box11133_8_gram3 box11133_8_gram14
private theorem box11133_8_gram2_checked : box11133_8_gram2.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box11133_8_gram2_run box11133_8_gram2_left_eq box11133_8_gram2_right_eq box11133_8_gram3_checked box11133_8_gram14_checked

private def box11133_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram1_right.bind (run row11133Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11133_8_gram27_run0 : Option (Grid 12) := box11133_8_gram27_run0Rows.map Grid.ofRows
private theorem box11133_8_gram27_run0_eq : (box11133_8_gram1_right.bind (run row11133Orientation.signs 1 0x3041)) = box11133_8_gram27_run0 := by decide +kernel

private theorem box11133_8_gram27_run : box11133_8_gram1_right.bind (run row11133Orientation.signs 1 0x3041) = box11133_8_gram27_run0 :=
  box11133_8_gram27_run0_eq

def box11133_8_gram27 : Tree 12 := .close 1 0x3041
private theorem box11133_8_gram27_checked : box11133_8_gram27.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box11133_8_gram27_run (by decide +kernel)

def box11133_8_gram1 : Tree 12 := .split 0 0x0 3 4 (102681399283098) box11133_8_gram2 box11133_8_gram27
private theorem box11133_8_gram1_checked : box11133_8_gram1.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11133_8_gram1_run box11133_8_gram1_left_eq box11133_8_gram1_right_eq box11133_8_gram2_checked box11133_8_gram27_checked

private def box11133_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram0_right.bind (run row11133Orientation.signs 2 0xa6434361))).map Grid.toRows)
private def box11133_8_gram28_run0 : Option (Grid 12) := box11133_8_gram28_run0Rows.map Grid.ofRows
private theorem box11133_8_gram28_run0_eq : (box11133_8_gram0_right.bind (run row11133Orientation.signs 2 0xa6434361)) = box11133_8_gram28_run0 := by decide +kernel

private theorem box11133_8_gram28_run : box11133_8_gram0_right.bind (run row11133Orientation.signs 2 0xa6434361) = box11133_8_gram28_run0 :=
  box11133_8_gram28_run0_eq

private def box11133_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram28_run0 0 0 3 4 (74469515111850) false).map Grid.toRows)
private def box11133_8_gram28_left : Option (Grid 12) := box11133_8_gram28_leftRows.map Grid.ofRows
private theorem box11133_8_gram28_left_eq : splitChild? row11133Orientation.signs box11133_8_gram28_run0 0 0 3 4 (74469515111850) false = box11133_8_gram28_left := by decide +kernel

private def box11133_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram28_run0 0 0 3 4 (74469515111850) true).map Grid.toRows)
private def box11133_8_gram28_right : Option (Grid 12) := box11133_8_gram28_rightRows.map Grid.ofRows
private theorem box11133_8_gram28_right_eq : splitChild? row11133Orientation.signs box11133_8_gram28_run0 0 0 3 4 (74469515111850) true = box11133_8_gram28_right := by decide +kernel

private def box11133_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram28_left.bind (run row11133Orientation.signs 11 0x32107261213032102130321021303210213063943264))).map Grid.toRows)
private def box11133_8_gram29_run0 : Option (Grid 12) := box11133_8_gram29_run0Rows.map Grid.ofRows
private theorem box11133_8_gram29_run0_eq : (box11133_8_gram28_left.bind (run row11133Orientation.signs 11 0x32107261213032102130321021303210213063943264)) = box11133_8_gram29_run0 := by decide +kernel

private theorem box11133_8_gram29_run : box11133_8_gram28_left.bind (run row11133Orientation.signs 11 0x32107261213032102130321021303210213063943264) = box11133_8_gram29_run0 :=
  box11133_8_gram29_run0_eq

private def box11133_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram29_run0 0 0 3 6 (142522432355474) false).map Grid.toRows)
private def box11133_8_gram29_left : Option (Grid 12) := box11133_8_gram29_leftRows.map Grid.ofRows
private theorem box11133_8_gram29_left_eq : splitChild? row11133Orientation.signs box11133_8_gram29_run0 0 0 3 6 (142522432355474) false = box11133_8_gram29_left := by decide +kernel

private def box11133_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram29_run0 0 0 3 6 (142522432355474) true).map Grid.toRows)
private def box11133_8_gram29_right : Option (Grid 12) := box11133_8_gram29_rightRows.map Grid.ofRows
private theorem box11133_8_gram29_right_eq : splitChild? row11133Orientation.signs box11133_8_gram29_run0 0 0 3 6 (142522432355474) true = box11133_8_gram29_right := by decide +kernel

private def box11133_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram29_left.bind (run row11133Orientation.signs 1 0xa376))).map Grid.toRows)
private def box11133_8_gram30_run0 : Option (Grid 12) := box11133_8_gram30_run0Rows.map Grid.ofRows
private theorem box11133_8_gram30_run0_eq : (box11133_8_gram29_left.bind (run row11133Orientation.signs 1 0xa376)) = box11133_8_gram30_run0 := by decide +kernel

private theorem box11133_8_gram30_run : box11133_8_gram29_left.bind (run row11133Orientation.signs 1 0xa376) = box11133_8_gram30_run0 :=
  box11133_8_gram30_run0_eq

private def box11133_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram30_run0 0 0 3 4 (48350274754971) false).map Grid.toRows)
private def box11133_8_gram30_left : Option (Grid 12) := box11133_8_gram30_leftRows.map Grid.ofRows
private theorem box11133_8_gram30_left_eq : splitChild? row11133Orientation.signs box11133_8_gram30_run0 0 0 3 4 (48350274754971) false = box11133_8_gram30_left := by decide +kernel

private def box11133_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram30_run0 0 0 3 4 (48350274754971) true).map Grid.toRows)
private def box11133_8_gram30_right : Option (Grid 12) := box11133_8_gram30_rightRows.map Grid.ofRows
private theorem box11133_8_gram30_right_eq : splitChild? row11133Orientation.signs box11133_8_gram30_run0 0 0 3 4 (48350274754971) true = box11133_8_gram30_right := by decide +kernel

private def box11133_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram30_left.bind (run row11133Orientation.signs 3 0x908393644031))).map Grid.toRows)
private def box11133_8_gram31_run0 : Option (Grid 12) := box11133_8_gram31_run0Rows.map Grid.ofRows
private theorem box11133_8_gram31_run0_eq : (box11133_8_gram30_left.bind (run row11133Orientation.signs 3 0x908393644031)) = box11133_8_gram31_run0 := by decide +kernel

private theorem box11133_8_gram31_run : box11133_8_gram30_left.bind (run row11133Orientation.signs 3 0x908393644031) = box11133_8_gram31_run0 :=
  box11133_8_gram31_run0_eq

private def box11133_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram31_run0 0 0 3 6 (128178779304132) false).map Grid.toRows)
private def box11133_8_gram31_left : Option (Grid 12) := box11133_8_gram31_leftRows.map Grid.ofRows
private theorem box11133_8_gram31_left_eq : splitChild? row11133Orientation.signs box11133_8_gram31_run0 0 0 3 6 (128178779304132) false = box11133_8_gram31_left := by decide +kernel

private def box11133_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram31_run0 0 0 3 6 (128178779304132) true).map Grid.toRows)
private def box11133_8_gram31_right : Option (Grid 12) := box11133_8_gram31_rightRows.map Grid.ofRows
private theorem box11133_8_gram31_right_eq : splitChild? row11133Orientation.signs box11133_8_gram31_run0 0 0 3 6 (128178779304132) true = box11133_8_gram31_right := by decide +kernel

private theorem box11133_8_gram32_run : box11133_8_gram31_left.bind (run row11133Orientation.signs 0 0x0) = box11133_8_gram31_left :=
  run_from_zero row11133Orientation.signs 0 box11133_8_gram31_left

private def box11133_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram31_left 0 0 3 4 (35290654576531) false).map Grid.toRows)
private def box11133_8_gram32_left : Option (Grid 12) := box11133_8_gram32_leftRows.map Grid.ofRows
private theorem box11133_8_gram32_left_eq : splitChild? row11133Orientation.signs box11133_8_gram31_left 0 0 3 4 (35290654576531) false = box11133_8_gram32_left := by decide +kernel

private def box11133_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_8_gram31_left 0 0 3 4 (35290654576531) true).map Grid.toRows)
private def box11133_8_gram32_right : Option (Grid 12) := box11133_8_gram32_rightRows.map Grid.ofRows
private theorem box11133_8_gram32_right_eq : splitChild? row11133Orientation.signs box11133_8_gram31_left 0 0 3 4 (35290654576531) true = box11133_8_gram32_right := by decide +kernel

private def box11133_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram32_left.bind (run row11133Orientation.signs 31 0x32a6a376a2b5b2a532b4a673a643b243a342b398a397a2b5b2a5a964b943a643b243b398a397a2b5a964b943a643b243b398b943b3423240a39793644031))).map Grid.toRows)
private def box11133_8_gram33_run0 : Option (Grid 12) := box11133_8_gram33_run0Rows.map Grid.ofRows
private theorem box11133_8_gram33_run0_eq : (box11133_8_gram32_left.bind (run row11133Orientation.signs 31 0x32a6a376a2b5b2a532b4a673a643b243a342b398a397a2b5b2a5a964b943a643b243b398a397a2b5a964b943a643b243b398b943b3423240a39793644031)) = box11133_8_gram33_run0 := by decide +kernel

private theorem box11133_8_gram33_run : box11133_8_gram32_left.bind (run row11133Orientation.signs 31 0x32a6a376a2b5b2a532b4a673a643b243a342b398a397a2b5b2a5a964b943a643b243b398a397a2b5a964b943a643b243b398b943b3423240a39793644031) = box11133_8_gram33_run0 :=
  box11133_8_gram33_run0_eq

def box11133_8_gram33 : Tree 12 := .close 31 0x32a6a376a2b5b2a532b4a673a643b243a342b398a397a2b5b2a5a964b943a643b243b398a397a2b5a964b943a643b243b398b943b3423240a39793644031
private theorem box11133_8_gram33_checked : box11133_8_gram33.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box11133_8_gram33_run (by decide +kernel)

private def box11133_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram32_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_8_gram34_run0 : Option (Grid 12) := box11133_8_gram34_run0Rows.map Grid.ofRows
private theorem box11133_8_gram34_run0_eq : (box11133_8_gram32_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_8_gram34_run0 := by decide +kernel

private theorem box11133_8_gram34_run : box11133_8_gram32_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_8_gram34_run0 :=
  box11133_8_gram34_run0_eq

def box11133_8_gram34 : Tree 12 := .close 3 0x432032644031
private theorem box11133_8_gram34_checked : box11133_8_gram34.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box11133_8_gram34_run (by decide +kernel)

def box11133_8_gram32 : Tree 12 := .split 0 0x0 3 4 (35290654576531) box11133_8_gram33 box11133_8_gram34
private theorem box11133_8_gram32_checked : box11133_8_gram32.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram31_left = true :=
  Tree.checkToFrom_split_eq box11133_8_gram32_run box11133_8_gram32_left_eq box11133_8_gram32_right_eq box11133_8_gram33_checked box11133_8_gram34_checked

private def box11133_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram31_right.bind (run row11133Orientation.signs 32 0x206565736073537250725362705265325071321053767263517251426532213053205120321050977263426370636543906260322130532032105097904395629062213053a7a397936432646083706392436031))).map Grid.toRows)
private def box11133_8_gram35_run0 : Option (Grid 12) := box11133_8_gram35_run0Rows.map Grid.ofRows
private theorem box11133_8_gram35_run0_eq : (box11133_8_gram31_right.bind (run row11133Orientation.signs 32 0x206565736073537250725362705265325071321053767263517251426532213053205120321050977263426370636543906260322130532032105097904395629062213053a7a397936432646083706392436031)) = box11133_8_gram35_run0 := by decide +kernel

private def box11133_8_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram35_run0.bind (run row11133Orientation.signs 10 0x2065657360735372507253627052653250713210))).map Grid.toRows)
private def box11133_8_gram35_run32 : Option (Grid 12) := box11133_8_gram35_run32Rows.map Grid.ofRows
private theorem box11133_8_gram35_run32_eq : (box11133_8_gram35_run0.bind (run row11133Orientation.signs 10 0x2065657360735372507253627052653250713210)) = box11133_8_gram35_run32 := by decide +kernel

private theorem box11133_8_gram35_run : box11133_8_gram31_right.bind (run row11133Orientation.signs 42 0x206565736073537250725362705265325071321053767263517251426532213053205120321050977263426370636543906260322130532032105097904395629062213053a7a397936432646083706392436031) = box11133_8_gram35_run32 :=
  run_from_eq row11133Orientation.signs 32 10 0x206565736073537250725362705265325071321053767263517251426532213053205120321050977263426370636543906260322130532032105097904395629062213053a7a397936432646083706392436031 box11133_8_gram35_run0_eq (box11133_8_gram35_run32_eq)

def box11133_8_gram35 : Tree 12 := .close 42 0x206565736073537250725362705265325071321053767263517251426532213053205120321050977263426370636543906260322130532032105097904395629062213053a7a397936432646083706392436031
private theorem box11133_8_gram35_checked : box11133_8_gram35.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box11133_8_gram35_run (by decide +kernel)

def box11133_8_gram31 : Tree 12 := .split 3 0x908393644031 3 6 (128178779304132) box11133_8_gram32 box11133_8_gram35
private theorem box11133_8_gram31_checked : box11133_8_gram31.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box11133_8_gram31_run box11133_8_gram31_left_eq box11133_8_gram31_right_eq box11133_8_gram32_checked box11133_8_gram35_checked

private def box11133_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram30_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_8_gram36_run0 : Option (Grid 12) := box11133_8_gram36_run0Rows.map Grid.ofRows
private theorem box11133_8_gram36_run0_eq : (box11133_8_gram30_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_8_gram36_run0 := by decide +kernel

private theorem box11133_8_gram36_run : box11133_8_gram30_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_8_gram36_run0 :=
  box11133_8_gram36_run0_eq

def box11133_8_gram36 : Tree 12 := .close 3 0x432032644031
private theorem box11133_8_gram36_checked : box11133_8_gram36.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box11133_8_gram36_run (by decide +kernel)

def box11133_8_gram30 : Tree 12 := .split 1 0xa376 3 4 (48350274754971) box11133_8_gram31 box11133_8_gram36
private theorem box11133_8_gram30_checked : box11133_8_gram30.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box11133_8_gram30_run box11133_8_gram30_left_eq box11133_8_gram30_right_eq box11133_8_gram31_checked box11133_8_gram36_checked

private def box11133_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram29_right.bind (run row11133Orientation.signs 31 0x2153537251727261613021305320321050976194326470639043916290625062603292413241403143212130321063949364326460839163216343623261))).map Grid.toRows)
private def box11133_8_gram37_run0 : Option (Grid 12) := box11133_8_gram37_run0Rows.map Grid.ofRows
private theorem box11133_8_gram37_run0_eq : (box11133_8_gram29_right.bind (run row11133Orientation.signs 31 0x2153537251727261613021305320321050976194326470639043916290625062603292413241403143212130321063949364326460839163216343623261)) = box11133_8_gram37_run0 := by decide +kernel

private theorem box11133_8_gram37_run : box11133_8_gram29_right.bind (run row11133Orientation.signs 31 0x2153537251727261613021305320321050976194326470639043916290625062603292413241403143212130321063949364326460839163216343623261) = box11133_8_gram37_run0 :=
  box11133_8_gram37_run0_eq

def box11133_8_gram37 : Tree 12 := .close 31 0x2153537251727261613021305320321050976194326470639043916290625062603292413241403143212130321063949364326460839163216343623261
private theorem box11133_8_gram37_checked : box11133_8_gram37.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box11133_8_gram37_run (by decide +kernel)

def box11133_8_gram29 : Tree 12 := .split 11 0x32107261213032102130321021303210213063943264 3 6 (142522432355474) box11133_8_gram30 box11133_8_gram37
private theorem box11133_8_gram29_checked : box11133_8_gram29.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box11133_8_gram29_run box11133_8_gram29_left_eq box11133_8_gram29_right_eq box11133_8_gram30_checked box11133_8_gram37_checked

private def box11133_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_8_gram28_right.bind (run row11133Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11133_8_gram38_run0 : Option (Grid 12) := box11133_8_gram38_run0Rows.map Grid.ofRows
private theorem box11133_8_gram38_run0_eq : (box11133_8_gram28_right.bind (run row11133Orientation.signs 2 0x31203264)) = box11133_8_gram38_run0 := by decide +kernel

private theorem box11133_8_gram38_run : box11133_8_gram28_right.bind (run row11133Orientation.signs 2 0x31203264) = box11133_8_gram38_run0 :=
  box11133_8_gram38_run0_eq

def box11133_8_gram38 : Tree 12 := .close 2 0x31203264
private theorem box11133_8_gram38_checked : box11133_8_gram38.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box11133_8_gram38_run (by decide +kernel)

def box11133_8_gram28 : Tree 12 := .split 2 0xa6434361 3 4 (74469515111850) box11133_8_gram29 box11133_8_gram38
private theorem box11133_8_gram28_checked : box11133_8_gram28.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box11133_8_gram28_run box11133_8_gram28_left_eq box11133_8_gram28_right_eq box11133_8_gram29_checked box11133_8_gram38_checked

def box11133_8_gram0 : Tree 12 := .split 12 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b5b2a595a75142b042 3 6 (113835126252791) box11133_8_gram1 box11133_8_gram28
private theorem box11133_8_gram0_checked : box11133_8_gram0.checkToFrom row11133Orientation.signs (fun _ => false) box11133_8_start = true :=
  Tree.checkToFrom_split_eq box11133_8_gram0_run box11133_8_gram0_left_eq box11133_8_gram0_right_eq box11133_8_gram1_checked box11133_8_gram28_checked

def box11133_8 : CoherenceTree 12 := .box box11133_8_gram0

theorem box11133_8_checked : box11133_8.withAngles row11133Pattern row11133Orientation.signs row11133Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11133Pattern) (s := row11133Orientation.signs) (cuts := row11133Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11133_8_gram0)
    box11133_8_start_eq box11133_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
