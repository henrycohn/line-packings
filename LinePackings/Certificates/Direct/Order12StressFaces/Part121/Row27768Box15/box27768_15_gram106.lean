module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box15.Bounds

/-! # Gram checks for row 27768 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram76_right.bind (run row27768Orientation.signs 4 0x7642a25152103210))).map Grid.toRows)
private def box27768_15_gram106_run0 : Option (Grid 12) := box27768_15_gram106_run0Rows.map Grid.ofRows
private theorem box27768_15_gram106_run0_eq : (box27768_15_gram76_right.bind (run row27768Orientation.signs 4 0x7642a25152103210)) = box27768_15_gram106_run0 := by decide +kernel

private theorem box27768_15_gram106_run : box27768_15_gram76_right.bind (run row27768Orientation.signs 4 0x7642a25152103210) = box27768_15_gram106_run0 :=
  box27768_15_gram106_run0_eq

private def box27768_15_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram106_run0 0 0 0 5 (143719492372233) false).map Grid.toRows)
private def box27768_15_gram106_left : Option (Grid 12) := box27768_15_gram106_leftRows.map Grid.ofRows
private theorem box27768_15_gram106_left_eq : splitChild? row27768Orientation.signs box27768_15_gram106_run0 0 0 0 5 (143719492372233) false = box27768_15_gram106_left := by decide +kernel

private def box27768_15_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram106_run0 0 0 0 5 (143719492372233) true).map Grid.toRows)
private def box27768_15_gram106_right : Option (Grid 12) := box27768_15_gram106_rightRows.map Grid.ofRows
private theorem box27768_15_gram106_right_eq : splitChild? row27768Orientation.signs box27768_15_gram106_run0 0 0 0 5 (143719492372233) true = box27768_15_gram106_right := by decide +kernel

private def box27768_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram106_left.bind (run row27768Orientation.signs 9 0x905373547341439043506320753240515310))).map Grid.toRows)
private def box27768_15_gram107_run0 : Option (Grid 12) := box27768_15_gram107_run0Rows.map Grid.ofRows
private theorem box27768_15_gram107_run0_eq : (box27768_15_gram106_left.bind (run row27768Orientation.signs 9 0x905373547341439043506320753240515310)) = box27768_15_gram107_run0 := by decide +kernel

private theorem box27768_15_gram107_run : box27768_15_gram106_left.bind (run row27768Orientation.signs 9 0x905373547341439043506320753240515310) = box27768_15_gram107_run0 :=
  box27768_15_gram107_run0_eq

private def box27768_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram107_run0 0 0 1 2 (77413779066878) false).map Grid.toRows)
private def box27768_15_gram107_left : Option (Grid 12) := box27768_15_gram107_leftRows.map Grid.ofRows
private theorem box27768_15_gram107_left_eq : splitChild? row27768Orientation.signs box27768_15_gram107_run0 0 0 1 2 (77413779066878) false = box27768_15_gram107_left := by decide +kernel

private def box27768_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram107_run0 0 0 1 2 (77413779066878) true).map Grid.toRows)
private def box27768_15_gram107_right : Option (Grid 12) := box27768_15_gram107_rightRows.map Grid.ofRows
private theorem box27768_15_gram107_right_eq : splitChild? row27768Orientation.signs box27768_15_gram107_run0 0 0 1 2 (77413779066878) true = box27768_15_gram107_right := by decide +kernel

private def box27768_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram107_left.bind (run row27768Orientation.signs 14 0x872182a1823080a3a054a321a021a4757532a032a271a32173213210))).map Grid.toRows)
private def box27768_15_gram108_run0 : Option (Grid 12) := box27768_15_gram108_run0Rows.map Grid.ofRows
private theorem box27768_15_gram108_run0_eq : (box27768_15_gram107_left.bind (run row27768Orientation.signs 14 0x872182a1823080a3a054a321a021a4757532a032a271a32173213210)) = box27768_15_gram108_run0 := by decide +kernel

private theorem box27768_15_gram108_run : box27768_15_gram107_left.bind (run row27768Orientation.signs 14 0x872182a1823080a3a054a321a021a4757532a032a271a32173213210) = box27768_15_gram108_run0 :=
  box27768_15_gram108_run0_eq

private def box27768_15_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram108_run0 0 0 0 5 (132722931492699) false).map Grid.toRows)
private def box27768_15_gram108_left : Option (Grid 12) := box27768_15_gram108_leftRows.map Grid.ofRows
private theorem box27768_15_gram108_left_eq : splitChild? row27768Orientation.signs box27768_15_gram108_run0 0 0 0 5 (132722931492699) false = box27768_15_gram108_left := by decide +kernel

private def box27768_15_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram108_run0 0 0 0 5 (132722931492699) true).map Grid.toRows)
private def box27768_15_gram108_right : Option (Grid 12) := box27768_15_gram108_rightRows.map Grid.ofRows
private theorem box27768_15_gram108_right_eq : splitChild? row27768Orientation.signs box27768_15_gram108_run0 0 0 0 5 (132722931492699) true = box27768_15_gram108_right := by decide +kernel

private def box27768_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram108_left.bind (run row27768Orientation.signs 11 0x95409053954090539540905343509150954040515310))).map Grid.toRows)
private def box27768_15_gram109_run0 : Option (Grid 12) := box27768_15_gram109_run0Rows.map Grid.ofRows
private theorem box27768_15_gram109_run0_eq : (box27768_15_gram108_left.bind (run row27768Orientation.signs 11 0x95409053954090539540905343509150954040515310)) = box27768_15_gram109_run0 := by decide +kernel

private theorem box27768_15_gram109_run : box27768_15_gram108_left.bind (run row27768Orientation.signs 11 0x95409053954090539540905343509150954040515310) = box27768_15_gram109_run0 :=
  box27768_15_gram109_run0_eq

private def box27768_15_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram109_run0 0 0 1 2 (69490877881332) false).map Grid.toRows)
private def box27768_15_gram109_left : Option (Grid 12) := box27768_15_gram109_leftRows.map Grid.ofRows
private theorem box27768_15_gram109_left_eq : splitChild? row27768Orientation.signs box27768_15_gram109_run0 0 0 1 2 (69490877881332) false = box27768_15_gram109_left := by decide +kernel

private def box27768_15_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram109_run0 0 0 1 2 (69490877881332) true).map Grid.toRows)
private def box27768_15_gram109_right : Option (Grid 12) := box27768_15_gram109_rightRows.map Grid.ofRows
private theorem box27768_15_gram109_right_eq : splitChild? row27768Orientation.signs box27768_15_gram109_run0 0 0 1 2 (69490877881332) true = box27768_15_gram109_right := by decide +kernel

private def box27768_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram109_left.bind (run row27768Orientation.signs 32 0x86b963b998b682b6b26596b4b764b364b064b593b193b043b162b2818621b490b34082b6b064b193b043b362b2818621b49063b982b6b064b193b083b362b2818621b49082b6b193b083b062b2818621b34082b680a3b193b083b062b2818621a321b490b34082b6b193b083b062983282a1b281a2718621b490b34082b6715480a3b193b083b062753287a1b2818621a021b490b34082b6b193b083b062b281b490b34082b680a3b193b08382a18671a2717621a3217321a021b490b340715480a3b083b342753287a1a271a3217321a021b490b064715480a3b492b162b0627532a271a32173216321a021965064509640b2647154a0549253a452615260527532a27142519231732152103210))).map Grid.toRows)
private def box27768_15_gram110_run0 : Option (Grid 12) := box27768_15_gram110_run0Rows.map Grid.ofRows
private theorem box27768_15_gram110_run0_eq : (box27768_15_gram109_left.bind (run row27768Orientation.signs 32 0x86b963b998b682b6b26596b4b764b364b064b593b193b043b162b2818621b490b34082b6b064b193b043b362b2818621b49063b982b6b064b193b083b362b2818621b49082b6b193b083b062b2818621b34082b680a3b193b083b062b2818621a321b490b34082b6b193b083b062983282a1b281a2718621b490b34082b6715480a3b193b083b062753287a1b2818621a021b490b34082b6b193b083b062b281b490b34082b680a3b193b08382a18671a2717621a3217321a021b490b340715480a3b083b342753287a1a271a3217321a021b490b064715480a3b492b162b0627532a271a32173216321a021965064509640b2647154a0549253a452615260527532a27142519231732152103210)) = box27768_15_gram110_run0 := by decide +kernel

private def box27768_15_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram110_run0.bind (run row27768Orientation.signs 32 0x86b963b998b682b6b26596b4b764b364b064b593b193b043b162b2818621b490b34082b6b064b193b043b362b2818621b49063b982b6b064b193b083b362b2818621b49082b6b193b083b062b2818621b34082b680a3b193b083b062b2818621a321b490b34082b6b193b083b062983282a1b281a2718621b490b34082b6715480a3b193b083b062753287a1b2818621a021b490b34082b6b193b083b062b281b490b34082b680a3b193b08382a18671a2717621a3217321a021b490b340715480a3b083b342753287a1a271a321))).map Grid.toRows)
private def box27768_15_gram110_run32 : Option (Grid 12) := box27768_15_gram110_run32Rows.map Grid.ofRows
private theorem box27768_15_gram110_run32_eq : (box27768_15_gram110_run0.bind (run row27768Orientation.signs 32 0x86b963b998b682b6b26596b4b764b364b064b593b193b043b162b2818621b490b34082b6b064b193b043b362b2818621b49063b982b6b064b193b083b362b2818621b49082b6b193b083b062b2818621b34082b680a3b193b083b062b2818621a321b490b34082b6b193b083b062983282a1b281a2718621b490b34082b6715480a3b193b083b062753287a1b2818621a021b490b34082b6b193b083b062b281b490b34082b680a3b193b08382a18671a2717621a3217321a021b490b340715480a3b083b342753287a1a271a321)) = box27768_15_gram110_run32 := by decide +kernel

private def box27768_15_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram110_run32.bind (run row27768Orientation.signs 32 0x86b963b998b682b6b26596b4b764b364b064b593b193b043b162b2818621b490b34082b6b064b193b043b362b2818621b49063b982b6b064b193b083b362b2818621b49082b6b193b083b062b2818621b34082b680a3b193b083b062b2818621a321b490b34082b6b193b083b062983282a1b281a2718621b490b34082b6715480a3b193b083b062753287a1b281))).map Grid.toRows)
private def box27768_15_gram110_run64 : Option (Grid 12) := box27768_15_gram110_run64Rows.map Grid.ofRows
private theorem box27768_15_gram110_run64_eq : (box27768_15_gram110_run32.bind (run row27768Orientation.signs 32 0x86b963b998b682b6b26596b4b764b364b064b593b193b043b162b2818621b490b34082b6b064b193b043b362b2818621b49063b982b6b064b193b083b362b2818621b49082b6b193b083b062b2818621b34082b680a3b193b083b062b2818621a321b490b34082b6b193b083b062983282a1b281a2718621b490b34082b6715480a3b193b083b062753287a1b281)) = box27768_15_gram110_run64 := by decide +kernel

private def box27768_15_gram110_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram110_run64.bind (run row27768Orientation.signs 32 0x86b963b998b682b6b26596b4b764b364b064b593b193b043b162b2818621b490b34082b6b064b193b043b362b2818621b49063b982b6b064b193b083b362b2818621b49082b6b193b083b062b281))).map Grid.toRows)
private def box27768_15_gram110_run96 : Option (Grid 12) := box27768_15_gram110_run96Rows.map Grid.ofRows
private theorem box27768_15_gram110_run96_eq : (box27768_15_gram110_run64.bind (run row27768Orientation.signs 32 0x86b963b998b682b6b26596b4b764b364b064b593b193b043b162b2818621b490b34082b6b064b193b043b362b2818621b49063b982b6b064b193b083b362b2818621b49082b6b193b083b062b281)) = box27768_15_gram110_run96 := by decide +kernel

private def box27768_15_gram110_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram110_run96.bind (run row27768Orientation.signs 7 0x86b963b998b682b6b26596b4b764))).map Grid.toRows)
private def box27768_15_gram110_run128 : Option (Grid 12) := box27768_15_gram110_run128Rows.map Grid.ofRows
private theorem box27768_15_gram110_run128_eq : (box27768_15_gram110_run96.bind (run row27768Orientation.signs 7 0x86b963b998b682b6b26596b4b764)) = box27768_15_gram110_run128 := by decide +kernel

private theorem box27768_15_gram110_run : box27768_15_gram109_left.bind (run row27768Orientation.signs 135 0x86b963b998b682b6b26596b4b764b364b064b593b193b043b162b2818621b490b34082b6b064b193b043b362b2818621b49063b982b6b064b193b083b362b2818621b49082b6b193b083b062b2818621b34082b680a3b193b083b062b2818621a321b490b34082b6b193b083b062983282a1b281a2718621b490b34082b6715480a3b193b083b062753287a1b2818621a021b490b34082b6b193b083b062b281b490b34082b680a3b193b08382a18671a2717621a3217321a021b490b340715480a3b083b342753287a1a271a3217321a021b490b064715480a3b492b162b0627532a271a32173216321a021965064509640b2647154a0549253a452615260527532a27142519231732152103210) = box27768_15_gram110_run128 :=
  run_from_eq row27768Orientation.signs 32 103 0x86b963b998b682b6b26596b4b764b364b064b593b193b043b162b2818621b490b34082b6b064b193b043b362b2818621b49063b982b6b064b193b083b362b2818621b49082b6b193b083b062b2818621b34082b680a3b193b083b062b2818621a321b490b34082b6b193b083b062983282a1b281a2718621b490b34082b6715480a3b193b083b062753287a1b2818621a021b490b34082b6b193b083b062b281b490b34082b680a3b193b08382a18671a2717621a3217321a021b490b340715480a3b083b342753287a1a271a3217321a021b490b064715480a3b492b162b0627532a271a32173216321a021965064509640b2647154a0549253a452615260527532a27142519231732152103210 box27768_15_gram110_run0_eq (run_from_eq row27768Orientation.signs 32 71 0x86b963b998b682b6b26596b4b764b364b064b593b193b043b162b2818621b490b34082b6b064b193b043b362b2818621b49063b982b6b064b193b083b362b2818621b49082b6b193b083b062b2818621b34082b680a3b193b083b062b2818621a321b490b34082b6b193b083b062983282a1b281a2718621b490b34082b6715480a3b193b083b062753287a1b2818621a021b490b34082b6b193b083b062b281b490b34082b680a3b193b08382a18671a2717621a3217321a021b490b340715480a3b083b342753287a1a271a321 box27768_15_gram110_run32_eq (run_from_eq row27768Orientation.signs 32 39 0x86b963b998b682b6b26596b4b764b364b064b593b193b043b162b2818621b490b34082b6b064b193b043b362b2818621b49063b982b6b064b193b083b362b2818621b49082b6b193b083b062b2818621b34082b680a3b193b083b062b2818621a321b490b34082b6b193b083b062983282a1b281a2718621b490b34082b6715480a3b193b083b062753287a1b281 box27768_15_gram110_run64_eq (run_from_eq row27768Orientation.signs 32 7 0x86b963b998b682b6b26596b4b764b364b064b593b193b043b162b2818621b490b34082b6b064b193b043b362b2818621b49063b982b6b064b193b083b362b2818621b49082b6b193b083b062b281 box27768_15_gram110_run96_eq (box27768_15_gram110_run128_eq))))

private def box27768_15_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram110_run128 0 0 0 5 (127224651052932) false).map Grid.toRows)
private def box27768_15_gram110_left : Option (Grid 12) := box27768_15_gram110_leftRows.map Grid.ofRows
private theorem box27768_15_gram110_left_eq : splitChild? row27768Orientation.signs box27768_15_gram110_run128 0 0 0 5 (127224651052932) false = box27768_15_gram110_left := by decide +kernel

private def box27768_15_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram110_run128 0 0 0 5 (127224651052932) true).map Grid.toRows)
private def box27768_15_gram110_right : Option (Grid 12) := box27768_15_gram110_rightRows.map Grid.ofRows
private theorem box27768_15_gram110_right_eq : splitChild? row27768Orientation.signs box27768_15_gram110_run128 0 0 0 5 (127224651052932) true = box27768_15_gram110_right := by decide +kernel

private def box27768_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram110_left.bind (run row27768Orientation.signs 10 0xb3a8ba65b365b593a653b5626352b28153105210))).map Grid.toRows)
private def box27768_15_gram111_run0 : Option (Grid 12) := box27768_15_gram111_run0Rows.map Grid.ofRows
private theorem box27768_15_gram111_run0_eq : (box27768_15_gram110_left.bind (run row27768Orientation.signs 10 0xb3a8ba65b365b593a653b5626352b28153105210)) = box27768_15_gram111_run0 := by decide +kernel

private theorem box27768_15_gram111_run : box27768_15_gram110_left.bind (run row27768Orientation.signs 10 0xb3a8ba65b365b593a653b5626352b28153105210) = box27768_15_gram111_run0 :=
  box27768_15_gram111_run0_eq

def box27768_15_gram111 : Tree 12 := .close 10 0xb3a8ba65b365b593a653b5626352b28153105210
private theorem box27768_15_gram111_checked : box27768_15_gram111.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram110_left = true :=
  Tree.checkToFrom_close_eq box27768_15_gram111_run (by decide +kernel)

private def box27768_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram110_right.bind (run row27768Orientation.signs 15 0x32a882b6b265b274b764b593b562b3626352b781b281b490645053105210))).map Grid.toRows)
private def box27768_15_gram112_run0 : Option (Grid 12) := box27768_15_gram112_run0Rows.map Grid.ofRows
private theorem box27768_15_gram112_run0_eq : (box27768_15_gram110_right.bind (run row27768Orientation.signs 15 0x32a882b6b265b274b764b593b562b3626352b781b281b490645053105210)) = box27768_15_gram112_run0 := by decide +kernel

private theorem box27768_15_gram112_run : box27768_15_gram110_right.bind (run row27768Orientation.signs 15 0x32a882b6b265b274b764b593b562b3626352b781b281b490645053105210) = box27768_15_gram112_run0 :=
  box27768_15_gram112_run0_eq

def box27768_15_gram112 : Tree 12 := .close 15 0x32a882b6b265b274b764b593b562b3626352b781b281b490645053105210
private theorem box27768_15_gram112_checked : box27768_15_gram112.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram110_right = true :=
  Tree.checkToFrom_close_eq box27768_15_gram112_run (by decide +kernel)

def box27768_15_gram110 : Tree 12 := .split 135 0x86b963b998b682b6b26596b4b764b364b064b593b193b043b162b2818621b490b34082b6b064b193b043b362b2818621b49063b982b6b064b193b083b362b2818621b49082b6b193b083b062b2818621b34082b680a3b193b083b062b2818621a321b490b34082b6b193b083b062983282a1b281a2718621b490b34082b6715480a3b193b083b062753287a1b2818621a021b490b34082b6b193b083b062b281b490b34082b680a3b193b08382a18671a2717621a3217321a021b490b340715480a3b083b342753287a1a271a3217321a021b490b064715480a3b492b162b0627532a271a32173216321a021965064509640b2647154a0549253a452615260527532a27142519231732152103210 0 5 (127224651052932) box27768_15_gram111 box27768_15_gram112
private theorem box27768_15_gram110_checked : box27768_15_gram110.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram109_left = true :=
  Tree.checkToFrom_split_eq box27768_15_gram110_run box27768_15_gram110_left_eq box27768_15_gram110_right_eq box27768_15_gram111_checked box27768_15_gram112_checked

private def box27768_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram109_right.bind (run row27768Orientation.signs 32 0x536263b9b3a8ba65b365b593b362b28163b982b6b193b3428621b49082b6b296b083a653b492b162b0628621a321632196509640b264925361526052803282a18271a2514251923152103210))).map Grid.toRows)
private def box27768_15_gram113_run0 : Option (Grid 12) := box27768_15_gram113_run0Rows.map Grid.ofRows
private theorem box27768_15_gram113_run0_eq : (box27768_15_gram109_right.bind (run row27768Orientation.signs 32 0x536263b9b3a8ba65b365b593b362b28163b982b6b193b3428621b49082b6b296b083a653b492b162b0628621a321632196509640b264925361526052803282a18271a2514251923152103210)) = box27768_15_gram113_run0 := by decide +kernel

private def box27768_15_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram113_run0.bind (run row27768Orientation.signs 6 0x536263b9b3a8ba65b365b593))).map Grid.toRows)
private def box27768_15_gram113_run32 : Option (Grid 12) := box27768_15_gram113_run32Rows.map Grid.ofRows
private theorem box27768_15_gram113_run32_eq : (box27768_15_gram113_run0.bind (run row27768Orientation.signs 6 0x536263b9b3a8ba65b365b593)) = box27768_15_gram113_run32 := by decide +kernel

private theorem box27768_15_gram113_run : box27768_15_gram109_right.bind (run row27768Orientation.signs 38 0x536263b9b3a8ba65b365b593b362b28163b982b6b193b3428621b49082b6b296b083a653b492b162b0628621a321632196509640b264925361526052803282a18271a2514251923152103210) = box27768_15_gram113_run32 :=
  run_from_eq row27768Orientation.signs 32 6 0x536263b9b3a8ba65b365b593b362b28163b982b6b193b3428621b49082b6b296b083a653b492b162b0628621a321632196509640b264925361526052803282a18271a2514251923152103210 box27768_15_gram113_run0_eq (box27768_15_gram113_run32_eq)

def box27768_15_gram113 : Tree 12 := .close 38 0x536263b9b3a8ba65b365b593b362b28163b982b6b193b3428621b49082b6b296b083a653b492b162b0628621a321632196509640b264925361526052803282a18271a2514251923152103210
private theorem box27768_15_gram113_checked : box27768_15_gram113.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram109_right = true :=
  Tree.checkToFrom_close_eq box27768_15_gram113_run (by decide +kernel)

def box27768_15_gram109 : Tree 12 := .split 11 0x95409053954090539540905343509150954040515310 1 2 (69490877881332) box27768_15_gram110 box27768_15_gram113
private theorem box27768_15_gram109_checked : box27768_15_gram109.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram108_left = true :=
  Tree.checkToFrom_split_eq box27768_15_gram109_run box27768_15_gram109_left_eq box27768_15_gram109_right_eq box27768_15_gram110_checked box27768_15_gram113_checked

private def box27768_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram108_right.bind (run row27768Orientation.signs 19 0x91547154905395409053753287a1954090539540905395409053615240519150954053105210))).map Grid.toRows)
private def box27768_15_gram114_run0 : Option (Grid 12) := box27768_15_gram114_run0Rows.map Grid.ofRows
private theorem box27768_15_gram114_run0_eq : (box27768_15_gram108_right.bind (run row27768Orientation.signs 19 0x91547154905395409053753287a1954090539540905395409053615240519150954053105210)) = box27768_15_gram114_run0 := by decide +kernel

private theorem box27768_15_gram114_run : box27768_15_gram108_right.bind (run row27768Orientation.signs 19 0x91547154905395409053753287a1954090539540905395409053615240519150954053105210) = box27768_15_gram114_run0 :=
  box27768_15_gram114_run0_eq

private def box27768_15_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram114_run0 0 0 1 2 (69490877881332) false).map Grid.toRows)
private def box27768_15_gram114_left : Option (Grid 12) := box27768_15_gram114_leftRows.map Grid.ofRows
private theorem box27768_15_gram114_left_eq : splitChild? row27768Orientation.signs box27768_15_gram114_run0 0 0 1 2 (69490877881332) false = box27768_15_gram114_left := by decide +kernel

private def box27768_15_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram114_run0 0 0 1 2 (69490877881332) true).map Grid.toRows)
private def box27768_15_gram114_right : Option (Grid 12) := box27768_15_gram114_rightRows.map Grid.ofRows
private theorem box27768_15_gram114_right_eq : splitChild? row27768Orientation.signs box27768_15_gram114_run0 0 0 1 2 (69490877881332) true = box27768_15_gram114_right := by decide +kernel

private def box27768_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram114_left.bind (run row27768Orientation.signs 32 0x863282a1826186b996b863a898b69832813282a18261a251a6218621a32186b998b682b6b296a653a152983282a1a2518621a32163219650964082b6b264867392536352a1526152605282a1a2514251923176217321632152103210))).map Grid.toRows)
private def box27768_15_gram115_run0 : Option (Grid 12) := box27768_15_gram115_run0Rows.map Grid.ofRows
private theorem box27768_15_gram115_run0_eq : (box27768_15_gram114_left.bind (run row27768Orientation.signs 32 0x863282a1826186b996b863a898b69832813282a18261a251a6218621a32186b998b682b6b296a653a152983282a1a2518621a32163219650964082b6b264867392536352a1526152605282a1a2514251923176217321632152103210)) = box27768_15_gram115_run0 := by decide +kernel

private def box27768_15_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram115_run0.bind (run row27768Orientation.signs 14 0x863282a1826186b996b863a898b69832813282a18261a251a6218621))).map Grid.toRows)
private def box27768_15_gram115_run32 : Option (Grid 12) := box27768_15_gram115_run32Rows.map Grid.ofRows
private theorem box27768_15_gram115_run32_eq : (box27768_15_gram115_run0.bind (run row27768Orientation.signs 14 0x863282a1826186b996b863a898b69832813282a18261a251a6218621)) = box27768_15_gram115_run32 := by decide +kernel

private theorem box27768_15_gram115_run : box27768_15_gram114_left.bind (run row27768Orientation.signs 46 0x863282a1826186b996b863a898b69832813282a18261a251a6218621a32186b998b682b6b296a653a152983282a1a2518621a32163219650964082b6b264867392536352a1526152605282a1a2514251923176217321632152103210) = box27768_15_gram115_run32 :=
  run_from_eq row27768Orientation.signs 32 14 0x863282a1826186b996b863a898b69832813282a18261a251a6218621a32186b998b682b6b296a653a152983282a1a2518621a32163219650964082b6b264867392536352a1526152605282a1a2514251923176217321632152103210 box27768_15_gram115_run0_eq (box27768_15_gram115_run32_eq)

def box27768_15_gram115 : Tree 12 := .close 46 0x863282a1826186b996b863a898b69832813282a18261a251a6218621a32186b998b682b6b296a653a152983282a1a2518621a32163219650964082b6b264867392536352a1526152605282a1a2514251923176217321632152103210
private theorem box27768_15_gram115_checked : box27768_15_gram115.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram114_left = true :=
  Tree.checkToFrom_close_eq box27768_15_gram115_run (by decide +kernel)

private def box27768_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram114_right.bind (run row27768Orientation.signs 20 0x81628132826186b998b6983282a1a251862196509640a1526152605282a18271a251923152103210))).map Grid.toRows)
private def box27768_15_gram116_run0 : Option (Grid 12) := box27768_15_gram116_run0Rows.map Grid.ofRows
private theorem box27768_15_gram116_run0_eq : (box27768_15_gram114_right.bind (run row27768Orientation.signs 20 0x81628132826186b998b6983282a1a251862196509640a1526152605282a18271a251923152103210)) = box27768_15_gram116_run0 := by decide +kernel

private theorem box27768_15_gram116_run : box27768_15_gram114_right.bind (run row27768Orientation.signs 20 0x81628132826186b998b6983282a1a251862196509640a1526152605282a18271a251923152103210) = box27768_15_gram116_run0 :=
  box27768_15_gram116_run0_eq

def box27768_15_gram116 : Tree 12 := .close 20 0x81628132826186b998b6983282a1a251862196509640a1526152605282a18271a251923152103210
private theorem box27768_15_gram116_checked : box27768_15_gram116.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram114_right = true :=
  Tree.checkToFrom_close_eq box27768_15_gram116_run (by decide +kernel)

def box27768_15_gram114 : Tree 12 := .split 19 0x91547154905395409053753287a1954090539540905395409053615240519150954053105210 1 2 (69490877881332) box27768_15_gram115 box27768_15_gram116
private theorem box27768_15_gram114_checked : box27768_15_gram114.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram108_right = true :=
  Tree.checkToFrom_split_eq box27768_15_gram114_run box27768_15_gram114_left_eq box27768_15_gram114_right_eq box27768_15_gram115_checked box27768_15_gram116_checked

def box27768_15_gram108 : Tree 12 := .split 14 0x872182a1823080a3a054a321a021a4757532a032a271a32173213210 0 5 (132722931492699) box27768_15_gram109 box27768_15_gram114
private theorem box27768_15_gram108_checked : box27768_15_gram108.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram107_left = true :=
  Tree.checkToFrom_split_eq box27768_15_gram108_run box27768_15_gram108_left_eq box27768_15_gram108_right_eq box27768_15_gram109_checked box27768_15_gram114_checked

private def box27768_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram107_right.bind (run row27768Orientation.signs 24 0x7154753287a175a18721732182a182a0715480a3753275a1a3217321a0217154a054a9537532a03252a1a25152103210))).map Grid.toRows)
private def box27768_15_gram117_run0 : Option (Grid 12) := box27768_15_gram117_run0Rows.map Grid.ofRows
private theorem box27768_15_gram117_run0_eq : (box27768_15_gram107_right.bind (run row27768Orientation.signs 24 0x7154753287a175a18721732182a182a0715480a3753275a1a3217321a0217154a054a9537532a03252a1a25152103210)) = box27768_15_gram117_run0 := by decide +kernel

private theorem box27768_15_gram117_run : box27768_15_gram107_right.bind (run row27768Orientation.signs 24 0x7154753287a175a18721732182a182a0715480a3753275a1a3217321a0217154a054a9537532a03252a1a25152103210) = box27768_15_gram117_run0 :=
  box27768_15_gram117_run0_eq

private def box27768_15_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram117_run0 0 0 0 5 (132722931492699) false).map Grid.toRows)
private def box27768_15_gram117_left : Option (Grid 12) := box27768_15_gram117_leftRows.map Grid.ofRows
private theorem box27768_15_gram117_left_eq : splitChild? row27768Orientation.signs box27768_15_gram117_run0 0 0 0 5 (132722931492699) false = box27768_15_gram117_left := by decide +kernel

private def box27768_15_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram117_run0 0 0 0 5 (132722931492699) true).map Grid.toRows)
private def box27768_15_gram117_right : Option (Grid 12) := box27768_15_gram117_rightRows.map Grid.ofRows
private theorem box27768_15_gram117_right_eq : splitChild? row27768Orientation.signs box27768_15_gram117_run0 0 0 0 5 (132722931492699) true = box27768_15_gram117_right := by decide +kernel

private def box27768_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram117_left.bind (run row27768Orientation.signs 25 0xa475a065a0219540a17571549053753275a1a6217321915095407154a6539053635261526052753240517321954053105210))).map Grid.toRows)
private def box27768_15_gram118_run0 : Option (Grid 12) := box27768_15_gram118_run0Rows.map Grid.ofRows
private theorem box27768_15_gram118_run0_eq : (box27768_15_gram117_left.bind (run row27768Orientation.signs 25 0xa475a065a0219540a17571549053753275a1a6217321915095407154a6539053635261526052753240517321954053105210)) = box27768_15_gram118_run0 := by decide +kernel

private theorem box27768_15_gram118_run : box27768_15_gram117_left.bind (run row27768Orientation.signs 25 0xa475a065a0219540a17571549053753275a1a6217321915095407154a6539053635261526052753240517321954053105210) = box27768_15_gram118_run0 :=
  box27768_15_gram118_run0_eq

private def box27768_15_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram118_run0 0 0 1 2 (85336680252424) false).map Grid.toRows)
private def box27768_15_gram118_left : Option (Grid 12) := box27768_15_gram118_leftRows.map Grid.ofRows
private theorem box27768_15_gram118_left_eq : splitChild? row27768Orientation.signs box27768_15_gram118_run0 0 0 1 2 (85336680252424) false = box27768_15_gram118_left := by decide +kernel

private def box27768_15_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_15_gram118_run0 0 0 1 2 (85336680252424) true).map Grid.toRows)
private def box27768_15_gram118_right : Option (Grid 12) := box27768_15_gram118_rightRows.map Grid.ofRows
private theorem box27768_15_gram118_right_eq : splitChild? row27768Orientation.signs box27768_15_gram118_run0 0 0 1 2 (85336680252424) true = box27768_15_gram118_right := by decide +kernel

private def box27768_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram118_left.bind (run row27768Orientation.signs 32 0x52b6b593b283b3428261b49086b998b6b083b492b062983282a1a25186b9b39898b682b6b2968621432196509640a120a065b26480a3a65392536352615260526042983282a18271a25142519231a621a32152103210))).map Grid.toRows)
private def box27768_15_gram119_run0 : Option (Grid 12) := box27768_15_gram119_run0Rows.map Grid.ofRows
private theorem box27768_15_gram119_run0_eq : (box27768_15_gram118_left.bind (run row27768Orientation.signs 32 0x52b6b593b283b3428261b49086b998b6b083b492b062983282a1a25186b9b39898b682b6b2968621432196509640a120a065b26480a3a65392536352615260526042983282a18271a25142519231a621a32152103210)) = box27768_15_gram119_run0 := by decide +kernel

private def box27768_15_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram119_run0.bind (run row27768Orientation.signs 11 0x52b6b593b283b3428261b49086b998b6b083b492b062))).map Grid.toRows)
private def box27768_15_gram119_run32 : Option (Grid 12) := box27768_15_gram119_run32Rows.map Grid.ofRows
private theorem box27768_15_gram119_run32_eq : (box27768_15_gram119_run0.bind (run row27768Orientation.signs 11 0x52b6b593b283b3428261b49086b998b6b083b492b062)) = box27768_15_gram119_run32 := by decide +kernel

private theorem box27768_15_gram119_run : box27768_15_gram118_left.bind (run row27768Orientation.signs 43 0x52b6b593b283b3428261b49086b998b6b083b492b062983282a1a25186b9b39898b682b6b2968621432196509640a120a065b26480a3a65392536352615260526042983282a18271a25142519231a621a32152103210) = box27768_15_gram119_run32 :=
  run_from_eq row27768Orientation.signs 32 11 0x52b6b593b283b3428261b49086b998b6b083b492b062983282a1a25186b9b39898b682b6b2968621432196509640a120a065b26480a3a65392536352615260526042983282a18271a25142519231a621a32152103210 box27768_15_gram119_run0_eq (box27768_15_gram119_run32_eq)

def box27768_15_gram119 : Tree 12 := .close 43 0x52b6b593b283b3428261b49086b998b6b083b492b062983282a1a25186b9b39898b682b6b2968621432196509640a120a065b26480a3a65392536352615260526042983282a18271a25142519231a621a32152103210
private theorem box27768_15_gram119_checked : box27768_15_gram119.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram118_left = true :=
  Tree.checkToFrom_close_eq box27768_15_gram119_run (by decide +kernel)

private def box27768_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram118_right.bind (run row27768Orientation.signs 32 0x864086b996b898b698a596a584a564a5a475a9748064a954975480a38573a653635260527532843287a175a152a1867185718271a6217621a32173214321a02184a09650a94084a564a571a5a675a475a175a06580a3a65385a2a352635261526052a0426042753287a175a1a2514251a621a3217321a12052103210))).map Grid.toRows)
private def box27768_15_gram120_run0 : Option (Grid 12) := box27768_15_gram120_run0Rows.map Grid.ofRows
private theorem box27768_15_gram120_run0_eq : (box27768_15_gram118_right.bind (run row27768Orientation.signs 32 0x864086b996b898b698a596a584a564a5a475a9748064a954975480a38573a653635260527532843287a175a152a1867185718271a6217621a32173214321a02184a09650a94084a564a571a5a675a475a175a06580a3a65385a2a352635261526052a0426042753287a175a1a2514251a621a3217321a12052103210)) = box27768_15_gram120_run0 := by decide +kernel

private def box27768_15_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram120_run0.bind (run row27768Orientation.signs 30 0x864086b996b898b698a596a584a564a5a475a9748064a954975480a38573a653635260527532843287a175a152a1867185718271a6217621a3217321))).map Grid.toRows)
private def box27768_15_gram120_run32 : Option (Grid 12) := box27768_15_gram120_run32Rows.map Grid.ofRows
private theorem box27768_15_gram120_run32_eq : (box27768_15_gram120_run0.bind (run row27768Orientation.signs 30 0x864086b996b898b698a596a584a564a5a475a9748064a954975480a38573a653635260527532843287a175a152a1867185718271a6217621a3217321)) = box27768_15_gram120_run32 := by decide +kernel

private theorem box27768_15_gram120_run : box27768_15_gram118_right.bind (run row27768Orientation.signs 62 0x864086b996b898b698a596a584a564a5a475a9748064a954975480a38573a653635260527532843287a175a152a1867185718271a6217621a32173214321a02184a09650a94084a564a571a5a675a475a175a06580a3a65385a2a352635261526052a0426042753287a175a1a2514251a621a3217321a12052103210) = box27768_15_gram120_run32 :=
  run_from_eq row27768Orientation.signs 32 30 0x864086b996b898b698a596a584a564a5a475a9748064a954975480a38573a653635260527532843287a175a152a1867185718271a6217621a32173214321a02184a09650a94084a564a571a5a675a475a175a06580a3a65385a2a352635261526052a0426042753287a175a1a2514251a621a3217321a12052103210 box27768_15_gram120_run0_eq (box27768_15_gram120_run32_eq)

def box27768_15_gram120 : Tree 12 := .close 62 0x864086b996b898b698a596a584a564a5a475a9748064a954975480a38573a653635260527532843287a175a152a1867185718271a6217621a32173214321a02184a09650a94084a564a571a5a675a475a175a06580a3a65385a2a352635261526052a0426042753287a175a1a2514251a621a3217321a12052103210
private theorem box27768_15_gram120_checked : box27768_15_gram120.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram118_right = true :=
  Tree.checkToFrom_close_eq box27768_15_gram120_run (by decide +kernel)

def box27768_15_gram118 : Tree 12 := .split 25 0xa475a065a0219540a17571549053753275a1a6217321915095407154a6539053635261526052753240517321954053105210 1 2 (85336680252424) box27768_15_gram119 box27768_15_gram120
private theorem box27768_15_gram118_checked : box27768_15_gram118.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram117_left = true :=
  Tree.checkToFrom_split_eq box27768_15_gram118_run box27768_15_gram118_left_eq box27768_15_gram118_right_eq box27768_15_gram119_checked box27768_15_gram120_checked

private def box27768_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram117_right.bind (run row27768Orientation.signs 32 0x8460864086b996b898b698a596a584a564a5a975a675a954975480a3a65385a2a35263526052a042753275a182a152a186718571a2514251a0517621a321732195405210321071a521a5a475a175905361527532a25140517321954053105210))).map Grid.toRows)
private def box27768_15_gram121_run0 : Option (Grid 12) := box27768_15_gram121_run0Rows.map Grid.ofRows
private theorem box27768_15_gram121_run0_eq : (box27768_15_gram117_right.bind (run row27768Orientation.signs 32 0x8460864086b996b898b698a596a584a564a5a975a675a954975480a3a65385a2a35263526052a042753275a182a152a186718571a2514251a0517621a321732195405210321071a521a5a475a175905361527532a25140517321954053105210)) = box27768_15_gram121_run0 := by decide +kernel

private def box27768_15_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram121_run0.bind (run row27768Orientation.signs 16 0x8460864086b996b898b698a596a584a564a5a975a675a954975480a3a65385a2))).map Grid.toRows)
private def box27768_15_gram121_run32 : Option (Grid 12) := box27768_15_gram121_run32Rows.map Grid.ofRows
private theorem box27768_15_gram121_run32_eq : (box27768_15_gram121_run0.bind (run row27768Orientation.signs 16 0x8460864086b996b898b698a596a584a564a5a975a675a954975480a3a65385a2)) = box27768_15_gram121_run32 := by decide +kernel

private theorem box27768_15_gram121_run : box27768_15_gram117_right.bind (run row27768Orientation.signs 48 0x8460864086b996b898b698a596a584a564a5a975a675a954975480a3a65385a2a35263526052a042753275a182a152a186718571a2514251a0517621a321732195405210321071a521a5a475a175905361527532a25140517321954053105210) = box27768_15_gram121_run32 :=
  run_from_eq row27768Orientation.signs 32 16 0x8460864086b996b898b698a596a584a564a5a975a675a954975480a3a65385a2a35263526052a042753275a182a152a186718571a2514251a0517621a321732195405210321071a521a5a475a175905361527532a25140517321954053105210 box27768_15_gram121_run0_eq (box27768_15_gram121_run32_eq)

def box27768_15_gram121 : Tree 12 := .close 48 0x8460864086b996b898b698a596a584a564a5a975a675a954975480a3a65385a2a35263526052a042753275a182a152a186718571a2514251a0517621a321732195405210321071a521a5a475a175905361527532a25140517321954053105210
private theorem box27768_15_gram121_checked : box27768_15_gram121.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram117_right = true :=
  Tree.checkToFrom_close_eq box27768_15_gram121_run (by decide +kernel)

def box27768_15_gram117 : Tree 12 := .split 24 0x7154753287a175a18721732182a182a0715480a3753275a1a3217321a0217154a054a9537532a03252a1a25152103210 0 5 (132722931492699) box27768_15_gram118 box27768_15_gram121
private theorem box27768_15_gram117_checked : box27768_15_gram117.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram107_right = true :=
  Tree.checkToFrom_split_eq box27768_15_gram117_run box27768_15_gram117_left_eq box27768_15_gram117_right_eq box27768_15_gram118_checked box27768_15_gram121_checked

def box27768_15_gram107 : Tree 12 := .split 9 0x905373547341439043506320753240515310 1 2 (77413779066878) box27768_15_gram108 box27768_15_gram117
private theorem box27768_15_gram107_checked : box27768_15_gram107.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram106_left = true :=
  Tree.checkToFrom_split_eq box27768_15_gram107_run box27768_15_gram107_left_eq box27768_15_gram107_right_eq box27768_15_gram108_checked box27768_15_gram117_checked

private def box27768_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram106_right.bind (run row27768Orientation.signs 32 0x76a1a681a6806150a640864086b996b898b696a5a09580435043a9526052a042604252a14051534184314031a62198a084a092a042a021a043909650615086409540a1204310a210a095a4755094a954425390538043a9526052a0426042753275a152a153418431403184a092a042a043909540a12053104310a210a0955094a954425390538043a95252a153414031a02184a092a043909540a12053104310a0955094a974a95497547354715480a390537532843282a1534140314390954082304310a095a975a47550949754a35480a39043753275a153414031a02143909540a475a354735471549043a0427532a0325341a321732143904310a97497547354a054905373a2a452a2514251405175214350954053105210))).map Grid.toRows)
private def box27768_15_gram122_run0 : Option (Grid 12) := box27768_15_gram122_run0Rows.map Grid.ofRows
private theorem box27768_15_gram122_run0_eq : (box27768_15_gram106_right.bind (run row27768Orientation.signs 32 0x76a1a681a6806150a640864086b996b898b696a5a09580435043a9526052a042604252a14051534184314031a62198a084a092a042a021a043909650615086409540a1204310a210a095a4755094a954425390538043a9526052a0426042753275a152a153418431403184a092a042a043909540a12053104310a210a0955094a954425390538043a95252a153414031a02184a092a043909540a12053104310a0955094a974a95497547354715480a390537532843282a1534140314390954082304310a095a975a47550949754a35480a39043753275a153414031a02143909540a475a354735471549043a0427532a0325341a321732143904310a97497547354a054905373a2a452a2514251405175214350954053105210)) = box27768_15_gram122_run0 := by decide +kernel

private def box27768_15_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram122_run0.bind (run row27768Orientation.signs 32 0x76a1a681a6806150a640864086b996b898b696a5a09580435043a9526052a042604252a14051534184314031a62198a084a092a042a021a043909650615086409540a1204310a210a095a4755094a954425390538043a9526052a0426042753275a152a153418431403184a092a042a043909540a12053104310a210a0955094a954425390538043a95252a153414031a02184a092a043909540a12053104310a0955094a974a95497547354715480a390537532843282a1534140314390954082304310a095a975a47550949754a35480a39043753275a15341))).map Grid.toRows)
private def box27768_15_gram122_run32 : Option (Grid 12) := box27768_15_gram122_run32Rows.map Grid.ofRows
private theorem box27768_15_gram122_run32_eq : (box27768_15_gram122_run0.bind (run row27768Orientation.signs 32 0x76a1a681a6806150a640864086b996b898b696a5a09580435043a9526052a042604252a14051534184314031a62198a084a092a042a021a043909650615086409540a1204310a210a095a4755094a954425390538043a9526052a0426042753275a152a153418431403184a092a042a043909540a12053104310a210a0955094a954425390538043a95252a153414031a02184a092a043909540a12053104310a0955094a974a95497547354715480a390537532843282a1534140314390954082304310a095a975a47550949754a35480a39043753275a15341)) = box27768_15_gram122_run32 := by decide +kernel

private def box27768_15_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram122_run32.bind (run row27768Orientation.signs 32 0x76a1a681a6806150a640864086b996b898b696a5a09580435043a9526052a042604252a14051534184314031a62198a084a092a042a021a043909650615086409540a1204310a210a095a4755094a954425390538043a9526052a0426042753275a152a153418431403184a092a042a043909540a12053104310a210a0955094a954425390538043a95252a153414031a02184a092a043909540))).map Grid.toRows)
private def box27768_15_gram122_run64 : Option (Grid 12) := box27768_15_gram122_run64Rows.map Grid.ofRows
private theorem box27768_15_gram122_run64_eq : (box27768_15_gram122_run32.bind (run row27768Orientation.signs 32 0x76a1a681a6806150a640864086b996b898b696a5a09580435043a9526052a042604252a14051534184314031a62198a084a092a042a021a043909650615086409540a1204310a210a095a4755094a954425390538043a9526052a0426042753275a152a153418431403184a092a042a043909540a12053104310a210a0955094a954425390538043a95252a153414031a02184a092a043909540)) = box27768_15_gram122_run64 := by decide +kernel

private def box27768_15_gram122_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram122_run64.bind (run row27768Orientation.signs 32 0x76a1a681a6806150a640864086b996b898b696a5a09580435043a9526052a042604252a14051534184314031a62198a084a092a042a021a043909650615086409540a1204310a210a095a4755094a954425390538043a9526052))).map Grid.toRows)
private def box27768_15_gram122_run96 : Option (Grid 12) := box27768_15_gram122_run96Rows.map Grid.ofRows
private theorem box27768_15_gram122_run96_eq : (box27768_15_gram122_run64.bind (run row27768Orientation.signs 32 0x76a1a681a6806150a640864086b996b898b696a5a09580435043a9526052a042604252a14051534184314031a62198a084a092a042a021a043909650615086409540a1204310a210a095a4755094a954425390538043a9526052)) = box27768_15_gram122_run96 := by decide +kernel

private def box27768_15_gram122_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_15_gram122_run96.bind (run row27768Orientation.signs 13 0x76a1a681a6806150a640864086b996b898b696a5a09580435043))).map Grid.toRows)
private def box27768_15_gram122_run128 : Option (Grid 12) := box27768_15_gram122_run128Rows.map Grid.ofRows
private theorem box27768_15_gram122_run128_eq : (box27768_15_gram122_run96.bind (run row27768Orientation.signs 13 0x76a1a681a6806150a640864086b996b898b696a5a09580435043)) = box27768_15_gram122_run128 := by decide +kernel

private theorem box27768_15_gram122_run : box27768_15_gram106_right.bind (run row27768Orientation.signs 141 0x76a1a681a6806150a640864086b996b898b696a5a09580435043a9526052a042604252a14051534184314031a62198a084a092a042a021a043909650615086409540a1204310a210a095a4755094a954425390538043a9526052a0426042753275a152a153418431403184a092a042a043909540a12053104310a210a0955094a954425390538043a95252a153414031a02184a092a043909540a12053104310a0955094a974a95497547354715480a390537532843282a1534140314390954082304310a095a975a47550949754a35480a39043753275a153414031a02143909540a475a354735471549043a0427532a0325341a321732143904310a97497547354a054905373a2a452a2514251405175214350954053105210) = box27768_15_gram122_run128 :=
  run_from_eq row27768Orientation.signs 32 109 0x76a1a681a6806150a640864086b996b898b696a5a09580435043a9526052a042604252a14051534184314031a62198a084a092a042a021a043909650615086409540a1204310a210a095a4755094a954425390538043a9526052a0426042753275a152a153418431403184a092a042a043909540a12053104310a210a0955094a954425390538043a95252a153414031a02184a092a043909540a12053104310a0955094a974a95497547354715480a390537532843282a1534140314390954082304310a095a975a47550949754a35480a39043753275a153414031a02143909540a475a354735471549043a0427532a0325341a321732143904310a97497547354a054905373a2a452a2514251405175214350954053105210 box27768_15_gram122_run0_eq (run_from_eq row27768Orientation.signs 32 77 0x76a1a681a6806150a640864086b996b898b696a5a09580435043a9526052a042604252a14051534184314031a62198a084a092a042a021a043909650615086409540a1204310a210a095a4755094a954425390538043a9526052a0426042753275a152a153418431403184a092a042a043909540a12053104310a210a0955094a954425390538043a95252a153414031a02184a092a043909540a12053104310a0955094a974a95497547354715480a390537532843282a1534140314390954082304310a095a975a47550949754a35480a39043753275a15341 box27768_15_gram122_run32_eq (run_from_eq row27768Orientation.signs 32 45 0x76a1a681a6806150a640864086b996b898b696a5a09580435043a9526052a042604252a14051534184314031a62198a084a092a042a021a043909650615086409540a1204310a210a095a4755094a954425390538043a9526052a0426042753275a152a153418431403184a092a042a043909540a12053104310a210a0955094a954425390538043a95252a153414031a02184a092a043909540 box27768_15_gram122_run64_eq (run_from_eq row27768Orientation.signs 32 13 0x76a1a681a6806150a640864086b996b898b696a5a09580435043a9526052a042604252a14051534184314031a62198a084a092a042a021a043909650615086409540a1204310a210a095a4755094a954425390538043a9526052 box27768_15_gram122_run96_eq (box27768_15_gram122_run128_eq))))

def box27768_15_gram122 : Tree 12 := .close 141 0x76a1a681a6806150a640864086b996b898b696a5a09580435043a9526052a042604252a14051534184314031a62198a084a092a042a021a043909650615086409540a1204310a210a095a4755094a954425390538043a9526052a0426042753275a152a153418431403184a092a042a043909540a12053104310a210a0955094a954425390538043a95252a153414031a02184a092a043909540a12053104310a0955094a974a95497547354715480a390537532843282a1534140314390954082304310a095a975a47550949754a35480a39043753275a153414031a02143909540a475a354735471549043a0427532a0325341a321732143904310a97497547354a054905373a2a452a2514251405175214350954053105210
private theorem box27768_15_gram122_checked : box27768_15_gram122.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram106_right = true :=
  Tree.checkToFrom_close_eq box27768_15_gram122_run (by decide +kernel)

def box27768_15_gram106 : Tree 12 := .split 4 0x7642a25152103210 0 5 (143719492372233) box27768_15_gram107 box27768_15_gram122
theorem box27768_15_gram106_checked : box27768_15_gram106.checkToFrom row27768Orientation.signs (fun _ => false) box27768_15_gram76_right = true :=
  Tree.checkToFrom_split_eq box27768_15_gram106_run box27768_15_gram106_left_eq box27768_15_gram106_right_eq box27768_15_gram107_checked box27768_15_gram122_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
