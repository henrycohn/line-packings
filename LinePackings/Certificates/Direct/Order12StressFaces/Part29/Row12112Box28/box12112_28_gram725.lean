module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram683_right.bind (run row12112Orientation.signs 7 0x75637683b2635163516265326132))).map Grid.toRows)
private def box12112_28_gram725_run0 : Option (Grid 12) := box12112_28_gram725_run0Rows.map Grid.ofRows
private theorem box12112_28_gram725_run0_eq : (box12112_28_gram683_right.bind (run row12112Orientation.signs 7 0x75637683b2635163516265326132)) = box12112_28_gram725_run0 := by decide +kernel

private theorem box12112_28_gram725_run : box12112_28_gram683_right.bind (run row12112Orientation.signs 7 0x75637683b2635163516265326132) = box12112_28_gram725_run0 :=
  box12112_28_gram725_run0_eq

private def box12112_28_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram725_run0 0 0 2 8 (-141507325715166) false).map Grid.toRows)
private def box12112_28_gram725_left : Option (Grid 12) := box12112_28_gram725_leftRows.map Grid.ofRows
private theorem box12112_28_gram725_left_eq : splitChild? row12112Orientation.signs box12112_28_gram725_run0 0 0 2 8 (-141507325715166) false = box12112_28_gram725_left := by decide +kernel

private def box12112_28_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram725_run0 0 0 2 8 (-141507325715166) true).map Grid.toRows)
private def box12112_28_gram725_right : Option (Grid 12) := box12112_28_gram725_rightRows.map Grid.ofRows
private theorem box12112_28_gram725_right_eq : splitChild? row12112Orientation.signs box12112_28_gram725_run0 0 0 2 8 (-141507325715166) true = box12112_28_gram725_right := by decide +kernel

private theorem box12112_28_gram726_run : box12112_28_gram725_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram725_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram725_left

private def box12112_28_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram725_left 0 0 2 3 (41018641933202) false).map Grid.toRows)
private def box12112_28_gram726_left : Option (Grid 12) := box12112_28_gram726_leftRows.map Grid.ofRows
private theorem box12112_28_gram726_left_eq : splitChild? row12112Orientation.signs box12112_28_gram725_left 0 0 2 3 (41018641933202) false = box12112_28_gram726_left := by decide +kernel

private def box12112_28_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram725_left 0 0 2 3 (41018641933202) true).map Grid.toRows)
private def box12112_28_gram726_right : Option (Grid 12) := box12112_28_gram726_rightRows.map Grid.ofRows
private theorem box12112_28_gram726_right_eq : splitChild? row12112Orientation.signs box12112_28_gram725_left 0 0 2 3 (41018641933202) true = box12112_28_gram726_right := by decide +kernel

private def box12112_28_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram726_left.bind (run row12112Orientation.signs 3 0x7283b1732130))).map Grid.toRows)
private def box12112_28_gram727_run0 : Option (Grid 12) := box12112_28_gram727_run0Rows.map Grid.ofRows
private theorem box12112_28_gram727_run0_eq : (box12112_28_gram726_left.bind (run row12112Orientation.signs 3 0x7283b1732130)) = box12112_28_gram727_run0 := by decide +kernel

private theorem box12112_28_gram727_run : box12112_28_gram726_left.bind (run row12112Orientation.signs 3 0x7283b1732130) = box12112_28_gram727_run0 :=
  box12112_28_gram727_run0_eq

private def box12112_28_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram727_run0 0 0 3 6 (56241106166754) false).map Grid.toRows)
private def box12112_28_gram727_left : Option (Grid 12) := box12112_28_gram727_leftRows.map Grid.ofRows
private theorem box12112_28_gram727_left_eq : splitChild? row12112Orientation.signs box12112_28_gram727_run0 0 0 3 6 (56241106166754) false = box12112_28_gram727_left := by decide +kernel

private def box12112_28_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram727_run0 0 0 3 6 (56241106166754) true).map Grid.toRows)
private def box12112_28_gram727_right : Option (Grid 12) := box12112_28_gram727_rightRows.map Grid.ofRows
private theorem box12112_28_gram727_right_eq : splitChild? row12112Orientation.signs box12112_28_gram727_run0 0 0 3 6 (56241106166754) true = box12112_28_gram727_right := by decide +kernel

private def box12112_28_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram727_left.bind (run row12112Orientation.signs 8 0xb263b372b263b3727285756376836532))).map Grid.toRows)
private def box12112_28_gram728_run0 : Option (Grid 12) := box12112_28_gram728_run0Rows.map Grid.ofRows
private theorem box12112_28_gram728_run0_eq : (box12112_28_gram727_left.bind (run row12112Orientation.signs 8 0xb263b372b263b3727285756376836532)) = box12112_28_gram728_run0 := by decide +kernel

private theorem box12112_28_gram728_run : box12112_28_gram727_left.bind (run row12112Orientation.signs 8 0xb263b372b263b3727285756376836532) = box12112_28_gram728_run0 :=
  box12112_28_gram728_run0_eq

private def box12112_28_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram728_run0 0 0 2 8 (-152780222060812) false).map Grid.toRows)
private def box12112_28_gram728_left : Option (Grid 12) := box12112_28_gram728_leftRows.map Grid.ofRows
private theorem box12112_28_gram728_left_eq : splitChild? row12112Orientation.signs box12112_28_gram728_run0 0 0 2 8 (-152780222060812) false = box12112_28_gram728_left := by decide +kernel

private def box12112_28_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram728_run0 0 0 2 8 (-152780222060812) true).map Grid.toRows)
private def box12112_28_gram728_right : Option (Grid 12) := box12112_28_gram728_rightRows.map Grid.ofRows
private theorem box12112_28_gram728_right_eq : splitChild? row12112Orientation.signs box12112_28_gram728_run0 0 0 2 8 (-152780222060812) true = box12112_28_gram728_right := by decide +kernel

private def box12112_28_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram728_left.bind (run row12112Orientation.signs 8 0xb263b3727285b263b372753272835082))).map Grid.toRows)
private def box12112_28_gram729_run0 : Option (Grid 12) := box12112_28_gram729_run0Rows.map Grid.ofRows
private theorem box12112_28_gram729_run0_eq : (box12112_28_gram728_left.bind (run row12112Orientation.signs 8 0xb263b3727285b263b372753272835082)) = box12112_28_gram729_run0 := by decide +kernel

private theorem box12112_28_gram729_run : box12112_28_gram728_left.bind (run row12112Orientation.signs 8 0xb263b3727285b263b372753272835082) = box12112_28_gram729_run0 :=
  box12112_28_gram729_run0_eq

private def box12112_28_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram729_run0 0 0 2 3 (34898502095956) false).map Grid.toRows)
private def box12112_28_gram729_left : Option (Grid 12) := box12112_28_gram729_leftRows.map Grid.ofRows
private theorem box12112_28_gram729_left_eq : splitChild? row12112Orientation.signs box12112_28_gram729_run0 0 0 2 3 (34898502095956) false = box12112_28_gram729_left := by decide +kernel

private def box12112_28_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram729_run0 0 0 2 3 (34898502095956) true).map Grid.toRows)
private def box12112_28_gram729_right : Option (Grid 12) := box12112_28_gram729_rightRows.map Grid.ofRows
private theorem box12112_28_gram729_right_eq : splitChild? row12112Orientation.signs box12112_28_gram729_run0 0 0 2 3 (34898502095956) true = box12112_28_gram729_right := by decide +kernel

private def box12112_28_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram729_left.bind (run row12112Orientation.signs 30 0x51bab1a4a15454bab4324310b563b263b372b1324251405154ba7285b4324251421054ba7283b563b2635163b372b362506275326532613251322130))).map Grid.toRows)
private def box12112_28_gram730_run0 : Option (Grid 12) := box12112_28_gram730_run0Rows.map Grid.ofRows
private theorem box12112_28_gram730_run0_eq : (box12112_28_gram729_left.bind (run row12112Orientation.signs 30 0x51bab1a4a15454bab4324310b563b263b372b1324251405154ba7285b4324251421054ba7283b563b2635163b372b362506275326532613251322130)) = box12112_28_gram730_run0 := by decide +kernel

private theorem box12112_28_gram730_run : box12112_28_gram729_left.bind (run row12112Orientation.signs 30 0x51bab1a4a15454bab4324310b563b263b372b1324251405154ba7285b4324251421054ba7283b563b2635163b372b362506275326532613251322130) = box12112_28_gram730_run0 :=
  box12112_28_gram730_run0_eq

def box12112_28_gram730 : Tree 12 := .close 30 0x51bab1a4a15454bab4324310b563b263b372b1324251405154ba7285b4324251421054ba7283b563b2635163b372b362506275326532613251322130
private theorem box12112_28_gram730_checked : box12112_28_gram730.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram729_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram730_run (by decide +kernel)

private def box12112_28_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram729_right.bind (run row12112Orientation.signs 32 0x8094847374b243b2b37290628062b432423140314321429672858673b26343b2b3727532b432743242b192716451425154ba7632b432b13271324310b263b372425140515120421054ba72857283b563b2635382b372753265326132513260322130))).map Grid.toRows)
private def box12112_28_gram731_run0 : Option (Grid 12) := box12112_28_gram731_run0Rows.map Grid.ofRows
private theorem box12112_28_gram731_run0_eq : (box12112_28_gram729_right.bind (run row12112Orientation.signs 32 0x8094847374b243b2b37290628062b432423140314321429672858673b26343b2b3727532b432743242b192716451425154ba7632b432b13271324310b263b372425140515120421054ba72857283b563b2635382b372753265326132513260322130)) = box12112_28_gram731_run0 := by decide +kernel

private def box12112_28_gram731_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram731_run0.bind (run row12112Orientation.signs 17 0x8094847374b243b2b37290628062b432423140314321429672858673b26343b2b372))).map Grid.toRows)
private def box12112_28_gram731_run32 : Option (Grid 12) := box12112_28_gram731_run32Rows.map Grid.ofRows
private theorem box12112_28_gram731_run32_eq : (box12112_28_gram731_run0.bind (run row12112Orientation.signs 17 0x8094847374b243b2b37290628062b432423140314321429672858673b26343b2b372)) = box12112_28_gram731_run32 := by decide +kernel

private theorem box12112_28_gram731_run : box12112_28_gram729_right.bind (run row12112Orientation.signs 49 0x8094847374b243b2b37290628062b432423140314321429672858673b26343b2b3727532b432743242b192716451425154ba7632b432b13271324310b263b372425140515120421054ba72857283b563b2635382b372753265326132513260322130) = box12112_28_gram731_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x8094847374b243b2b37290628062b432423140314321429672858673b26343b2b3727532b432743242b192716451425154ba7632b432b13271324310b263b372425140515120421054ba72857283b563b2635382b372753265326132513260322130 box12112_28_gram731_run0_eq (box12112_28_gram731_run32_eq)

def box12112_28_gram731 : Tree 12 := .close 49 0x8094847374b243b2b37290628062b432423140314321429672858673b26343b2b3727532b432743242b192716451425154ba7632b432b13271324310b263b372425140515120421054ba72857283b563b2635382b372753265326132513260322130
private theorem box12112_28_gram731_checked : box12112_28_gram731.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram729_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram731_run (by decide +kernel)

def box12112_28_gram729 : Tree 12 := .split 8 0xb263b3727285b263b372753272835082 2 3 (34898502095956) box12112_28_gram730 box12112_28_gram731
private theorem box12112_28_gram729_checked : box12112_28_gram729.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram728_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram729_run box12112_28_gram729_left_eq box12112_28_gram729_right_eq box12112_28_gram730_checked box12112_28_gram731_checked

private def box12112_28_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram728_right.bind (run row12112Orientation.signs 9 0xa253a3b5b563b372a3b6b263b37272838652))).map Grid.toRows)
private def box12112_28_gram732_run0 : Option (Grid 12) := box12112_28_gram732_run0Rows.map Grid.ofRows
private theorem box12112_28_gram732_run0_eq : (box12112_28_gram728_right.bind (run row12112Orientation.signs 9 0xa253a3b5b563b372a3b6b263b37272838652)) = box12112_28_gram732_run0 := by decide +kernel

private theorem box12112_28_gram732_run : box12112_28_gram728_right.bind (run row12112Orientation.signs 9 0xa253a3b5b563b372a3b6b263b37272838652) = box12112_28_gram732_run0 :=
  box12112_28_gram732_run0_eq

private def box12112_28_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram732_run0 0 0 2 3 (34898502095956) false).map Grid.toRows)
private def box12112_28_gram732_left : Option (Grid 12) := box12112_28_gram732_leftRows.map Grid.ofRows
private theorem box12112_28_gram732_left_eq : splitChild? row12112Orientation.signs box12112_28_gram732_run0 0 0 2 3 (34898502095956) false = box12112_28_gram732_left := by decide +kernel

private def box12112_28_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram732_run0 0 0 2 3 (34898502095956) true).map Grid.toRows)
private def box12112_28_gram732_right : Option (Grid 12) := box12112_28_gram732_rightRows.map Grid.ofRows
private theorem box12112_28_gram732_right_eq : splitChild? row12112Orientation.signs box12112_28_gram732_run0 0 0 2 3 (34898502095956) true = box12112_28_gram732_right := by decide +kernel

private def box12112_28_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram732_left.bind (run row12112Orientation.signs 22 0x51baa1b8a8b5b1a5b863b563b3726532b132813251325386a186a8b581635163b832a6328632b53261322130))).map Grid.toRows)
private def box12112_28_gram733_run0 : Option (Grid 12) := box12112_28_gram733_run0Rows.map Grid.ofRows
private theorem box12112_28_gram733_run0_eq : (box12112_28_gram732_left.bind (run row12112Orientation.signs 22 0x51baa1b8a8b5b1a5b863b563b3726532b132813251325386a186a8b581635163b832a6328632b53261322130)) = box12112_28_gram733_run0 := by decide +kernel

private theorem box12112_28_gram733_run : box12112_28_gram732_left.bind (run row12112Orientation.signs 22 0x51baa1b8a8b5b1a5b863b563b3726532b132813251325386a186a8b581635163b832a6328632b53261322130) = box12112_28_gram733_run0 :=
  box12112_28_gram733_run0_eq

def box12112_28_gram733 : Tree 12 := .close 22 0x51baa1b8a8b5b1a5b863b563b3726532b132813251325386a186a8b581635163b832a6328632b53261322130
private theorem box12112_28_gram733_checked : box12112_28_gram733.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram732_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram733_run (by decide +kernel)

private def box12112_28_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram732_right.bind (run row12112Orientation.signs 18 0x51baa1b5b1a5b563b372a152b532b132a2b1b1a57283b2635382a152b532b13251322130))).map Grid.toRows)
private def box12112_28_gram734_run0 : Option (Grid 12) := box12112_28_gram734_run0Rows.map Grid.ofRows
private theorem box12112_28_gram734_run0_eq : (box12112_28_gram732_right.bind (run row12112Orientation.signs 18 0x51baa1b5b1a5b563b372a152b532b132a2b1b1a57283b2635382a152b532b13251322130)) = box12112_28_gram734_run0 := by decide +kernel

private theorem box12112_28_gram734_run : box12112_28_gram732_right.bind (run row12112Orientation.signs 18 0x51baa1b5b1a5b563b372a152b532b132a2b1b1a57283b2635382a152b532b13251322130) = box12112_28_gram734_run0 :=
  box12112_28_gram734_run0_eq

def box12112_28_gram734 : Tree 12 := .close 18 0x51baa1b5b1a5b563b372a152b532b132a2b1b1a57283b2635382a152b532b13251322130
private theorem box12112_28_gram734_checked : box12112_28_gram734.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram732_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram734_run (by decide +kernel)

def box12112_28_gram732 : Tree 12 := .split 9 0xa253a3b5b563b372a3b6b263b37272838652 2 3 (34898502095956) box12112_28_gram733 box12112_28_gram734
private theorem box12112_28_gram732_checked : box12112_28_gram732.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram728_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram732_run box12112_28_gram732_left_eq box12112_28_gram732_right_eq box12112_28_gram733_checked box12112_28_gram734_checked

def box12112_28_gram728 : Tree 12 := .split 8 0xb263b372b263b3727285756376836532 2 8 (-152780222060812) box12112_28_gram729 box12112_28_gram732
private theorem box12112_28_gram728_checked : box12112_28_gram728.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram727_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram728_run box12112_28_gram728_left_eq box12112_28_gram728_right_eq box12112_28_gram729_checked box12112_28_gram732_checked

private def box12112_28_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram727_right.bind (run row12112Orientation.signs 22 0xa3b672b3b873b563b263a6b2b372b362b263b372b362b263b372b362b263b37272857563b263768365326132))).map Grid.toRows)
private def box12112_28_gram735_run0 : Option (Grid 12) := box12112_28_gram735_run0Rows.map Grid.ofRows
private theorem box12112_28_gram735_run0_eq : (box12112_28_gram727_right.bind (run row12112Orientation.signs 22 0xa3b672b3b873b563b263a6b2b372b362b263b372b362b263b372b362b263b37272857563b263768365326132)) = box12112_28_gram735_run0 := by decide +kernel

private theorem box12112_28_gram735_run : box12112_28_gram727_right.bind (run row12112Orientation.signs 22 0xa3b672b3b873b563b263a6b2b372b362b263b372b362b263b372b362b263b37272857563b263768365326132) = box12112_28_gram735_run0 :=
  box12112_28_gram735_run0_eq

private def box12112_28_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram735_run0 0 0 2 8 (-152780222060812) false).map Grid.toRows)
private def box12112_28_gram735_left : Option (Grid 12) := box12112_28_gram735_leftRows.map Grid.ofRows
private theorem box12112_28_gram735_left_eq : splitChild? row12112Orientation.signs box12112_28_gram735_run0 0 0 2 8 (-152780222060812) false = box12112_28_gram735_left := by decide +kernel

private def box12112_28_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram735_run0 0 0 2 8 (-152780222060812) true).map Grid.toRows)
private def box12112_28_gram735_right : Option (Grid 12) := box12112_28_gram735_rightRows.map Grid.ofRows
private theorem box12112_28_gram735_right_eq : splitChild? row12112Orientation.signs box12112_28_gram735_run0 0 0 2 8 (-152780222060812) true = box12112_28_gram735_right := by decide +kernel

private def box12112_28_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram735_left.bind (run row12112Orientation.signs 11 0xa2b8a8b5b873b563b263b372b362b263b372a2857285))).map Grid.toRows)
private def box12112_28_gram736_run0 : Option (Grid 12) := box12112_28_gram736_run0Rows.map Grid.ofRows
private theorem box12112_28_gram736_run0_eq : (box12112_28_gram735_left.bind (run row12112Orientation.signs 11 0xa2b8a8b5b873b563b263b372b362b263b372a2857285)) = box12112_28_gram736_run0 := by decide +kernel

private theorem box12112_28_gram736_run : box12112_28_gram735_left.bind (run row12112Orientation.signs 11 0xa2b8a8b5b873b563b263b372b362b263b372a2857285) = box12112_28_gram736_run0 :=
  box12112_28_gram736_run0_eq

private def box12112_28_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram736_run0 0 0 2 3 (34898502095956) false).map Grid.toRows)
private def box12112_28_gram736_left : Option (Grid 12) := box12112_28_gram736_leftRows.map Grid.ofRows
private theorem box12112_28_gram736_left_eq : splitChild? row12112Orientation.signs box12112_28_gram736_run0 0 0 2 3 (34898502095956) false = box12112_28_gram736_left := by decide +kernel

private def box12112_28_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram736_run0 0 0 2 3 (34898502095956) true).map Grid.toRows)
private def box12112_28_gram736_right : Option (Grid 12) := box12112_28_gram736_rightRows.map Grid.ofRows
private theorem box12112_28_gram736_right_eq : splitChild? row12112Orientation.signs box12112_28_gram736_run0 0 0 2 3 (34898502095956) true = box12112_28_gram736_right := by decide +kernel

private def box12112_28_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram736_left.bind (run row12112Orientation.signs 13 0x51bab563b372a152b532b132a2b8a8b5b873b263b36251322130))).map Grid.toRows)
private def box12112_28_gram737_run0 : Option (Grid 12) := box12112_28_gram737_run0Rows.map Grid.ofRows
private theorem box12112_28_gram737_run0_eq : (box12112_28_gram736_left.bind (run row12112Orientation.signs 13 0x51bab563b372a152b532b132a2b8a8b5b873b263b36251322130)) = box12112_28_gram737_run0 := by decide +kernel

private theorem box12112_28_gram737_run : box12112_28_gram736_left.bind (run row12112Orientation.signs 13 0x51bab563b372a152b532b132a2b8a8b5b873b263b36251322130) = box12112_28_gram737_run0 :=
  box12112_28_gram737_run0_eq

def box12112_28_gram737 : Tree 12 := .close 13 0x51bab563b372a152b532b132a2b8a8b5b873b263b36251322130
private theorem box12112_28_gram737_checked : box12112_28_gram737.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram736_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram737_run (by decide +kernel)

private def box12112_28_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram736_right.bind (run row12112Orientation.signs 10 0x51bab1a551bab5635382a1526532b13251322130))).map Grid.toRows)
private def box12112_28_gram738_run0 : Option (Grid 12) := box12112_28_gram738_run0Rows.map Grid.ofRows
private theorem box12112_28_gram738_run0_eq : (box12112_28_gram736_right.bind (run row12112Orientation.signs 10 0x51bab1a551bab5635382a1526532b13251322130)) = box12112_28_gram738_run0 := by decide +kernel

private theorem box12112_28_gram738_run : box12112_28_gram736_right.bind (run row12112Orientation.signs 10 0x51bab1a551bab5635382a1526532b13251322130) = box12112_28_gram738_run0 :=
  box12112_28_gram738_run0_eq

def box12112_28_gram738 : Tree 12 := .close 10 0x51bab1a551bab5635382a1526532b13251322130
private theorem box12112_28_gram738_checked : box12112_28_gram738.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram736_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram738_run (by decide +kernel)

def box12112_28_gram736 : Tree 12 := .split 11 0xa2b8a8b5b873b563b263b372b362b263b372a2857285 2 3 (34898502095956) box12112_28_gram737 box12112_28_gram738
private theorem box12112_28_gram736_checked : box12112_28_gram736.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram735_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram736_run box12112_28_gram736_left_eq box12112_28_gram736_right_eq box12112_28_gram737_checked box12112_28_gram738_checked

private def box12112_28_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram735_right.bind (run row12112Orientation.signs 32 0xb1a4a154b1636153b3726532b432532154ba51ba42979286a18642a5a86586b3b873b563b263816374b2b372b3628632b532b432b132a6b8a2b8429774969286a8b542a586b376b372b3b8738673b563b263b372a6327632a2b8a8b57283b832))).map Grid.toRows)
private def box12112_28_gram739_run0 : Option (Grid 12) := box12112_28_gram739_run0Rows.map Grid.ofRows
private theorem box12112_28_gram739_run0_eq : (box12112_28_gram735_right.bind (run row12112Orientation.signs 32 0xb1a4a154b1636153b3726532b432532154ba51ba42979286a18642a5a86586b3b873b563b263816374b2b372b3628632b532b432b132a6b8a2b8429774969286a8b542a586b376b372b3b8738673b563b263b372a6327632a2b8a8b57283b832)) = box12112_28_gram739_run0 := by decide +kernel

private def box12112_28_gram739_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram739_run0.bind (run row12112Orientation.signs 16 0xb1a4a154b1636153b3726532b432532154ba51ba42979286a18642a5a86586b3))).map Grid.toRows)
private def box12112_28_gram739_run32 : Option (Grid 12) := box12112_28_gram739_run32Rows.map Grid.ofRows
private theorem box12112_28_gram739_run32_eq : (box12112_28_gram739_run0.bind (run row12112Orientation.signs 16 0xb1a4a154b1636153b3726532b432532154ba51ba42979286a18642a5a86586b3)) = box12112_28_gram739_run32 := by decide +kernel

private theorem box12112_28_gram739_run : box12112_28_gram735_right.bind (run row12112Orientation.signs 48 0xb1a4a154b1636153b3726532b432532154ba51ba42979286a18642a5a86586b3b873b563b263816374b2b372b3628632b532b432b132a6b8a2b8429774969286a8b542a586b376b372b3b8738673b563b263b372a6327632a2b8a8b57283b832) = box12112_28_gram739_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb1a4a154b1636153b3726532b432532154ba51ba42979286a18642a5a86586b3b873b563b263816374b2b372b3628632b532b432b132a6b8a2b8429774969286a8b542a586b376b372b3b8738673b563b263b372a6327632a2b8a8b57283b832 box12112_28_gram739_run0_eq (box12112_28_gram739_run32_eq)

def box12112_28_gram739 : Tree 12 := .close 48 0xb1a4a154b1636153b3726532b432532154ba51ba42979286a18642a5a86586b3b873b563b263816374b2b372b3628632b532b432b132a6b8a2b8429774969286a8b542a586b376b372b3b8738673b563b263b372a6327632a2b8a8b57283b832
private theorem box12112_28_gram739_checked : box12112_28_gram739.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram735_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram739_run (by decide +kernel)

def box12112_28_gram735 : Tree 12 := .split 22 0xa3b672b3b873b563b263a6b2b372b362b263b372b362b263b372b362b263b37272857563b263768365326132 2 8 (-152780222060812) box12112_28_gram736 box12112_28_gram739
private theorem box12112_28_gram735_checked : box12112_28_gram735.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram727_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram735_run box12112_28_gram735_left_eq box12112_28_gram735_right_eq box12112_28_gram736_checked box12112_28_gram739_checked

def box12112_28_gram727 : Tree 12 := .split 3 0x7283b1732130 3 6 (56241106166754) box12112_28_gram728 box12112_28_gram735
private theorem box12112_28_gram727_checked : box12112_28_gram727.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram726_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram727_run box12112_28_gram727_left_eq box12112_28_gram727_right_eq box12112_28_gram728_checked box12112_28_gram735_checked

private def box12112_28_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram726_right.bind (run row12112Orientation.signs 9 0x728575327285752172857283b16251322130))).map Grid.toRows)
private def box12112_28_gram740_run0 : Option (Grid 12) := box12112_28_gram740_run0Rows.map Grid.ofRows
private theorem box12112_28_gram740_run0_eq : (box12112_28_gram726_right.bind (run row12112Orientation.signs 9 0x728575327285752172857283b16251322130)) = box12112_28_gram740_run0 := by decide +kernel

private theorem box12112_28_gram740_run : box12112_28_gram726_right.bind (run row12112Orientation.signs 9 0x728575327285752172857283b16251322130) = box12112_28_gram740_run0 :=
  box12112_28_gram740_run0_eq

private def box12112_28_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram740_run0 0 0 3 6 (56241106166754) false).map Grid.toRows)
private def box12112_28_gram740_left : Option (Grid 12) := box12112_28_gram740_leftRows.map Grid.ofRows
private theorem box12112_28_gram740_left_eq : splitChild? row12112Orientation.signs box12112_28_gram740_run0 0 0 3 6 (56241106166754) false = box12112_28_gram740_left := by decide +kernel

private def box12112_28_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram740_run0 0 0 3 6 (56241106166754) true).map Grid.toRows)
private def box12112_28_gram740_right : Option (Grid 12) := box12112_28_gram740_rightRows.map Grid.ofRows
private theorem box12112_28_gram740_right_eq : splitChild? row12112Orientation.signs box12112_28_gram740_run0 0 0 3 6 (56241106166754) true = box12112_28_gram740_right := by decide +kernel

private def box12112_28_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram740_left.bind (run row12112Orientation.signs 16 0xb372b263b372b263b372b263b063b372a0528673b2635063b372763265326032))).map Grid.toRows)
private def box12112_28_gram741_run0 : Option (Grid 12) := box12112_28_gram741_run0Rows.map Grid.ofRows
private theorem box12112_28_gram741_run0_eq : (box12112_28_gram740_left.bind (run row12112Orientation.signs 16 0xb372b263b372b263b372b263b063b372a0528673b2635063b372763265326032)) = box12112_28_gram741_run0 := by decide +kernel

private theorem box12112_28_gram741_run : box12112_28_gram740_left.bind (run row12112Orientation.signs 16 0xb372b263b372b263b372b263b063b372a0528673b2635063b372763265326032) = box12112_28_gram741_run0 :=
  box12112_28_gram741_run0_eq

private def box12112_28_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram741_run0 0 0 2 8 (-152780222060812) false).map Grid.toRows)
private def box12112_28_gram741_left : Option (Grid 12) := box12112_28_gram741_leftRows.map Grid.ofRows
private theorem box12112_28_gram741_left_eq : splitChild? row12112Orientation.signs box12112_28_gram741_run0 0 0 2 8 (-152780222060812) false = box12112_28_gram741_left := by decide +kernel

private def box12112_28_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram741_run0 0 0 2 8 (-152780222060812) true).map Grid.toRows)
private def box12112_28_gram741_right : Option (Grid 12) := box12112_28_gram741_rightRows.map Grid.ofRows
private theorem box12112_28_gram741_right_eq : splitChild? row12112Orientation.signs box12112_28_gram741_run0 0 0 2 8 (-152780222060812) true = box12112_28_gram741_right := by decide +kernel

private def box12112_28_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram741_left.bind (run row12112Orientation.signs 29 0x51bab1a5a1949183b563b372936265329271a1505120a0b89286a8b57285758372837183b5635382b082508280628152b8328632b1328132b032))).map Grid.toRows)
private def box12112_28_gram742_run0 : Option (Grid 12) := box12112_28_gram742_run0Rows.map Grid.ofRows
private theorem box12112_28_gram742_run0_eq : (box12112_28_gram741_left.bind (run row12112Orientation.signs 29 0x51bab1a5a1949183b563b372936265329271a1505120a0b89286a8b57285758372837183b5635382b082508280628152b8328632b1328132b032)) = box12112_28_gram742_run0 := by decide +kernel

private theorem box12112_28_gram742_run : box12112_28_gram741_left.bind (run row12112Orientation.signs 29 0x51bab1a5a1949183b563b372936265329271a1505120a0b89286a8b57285758372837183b5635382b082508280628152b8328632b1328132b032) = box12112_28_gram742_run0 :=
  box12112_28_gram742_run0_eq

def box12112_28_gram742 : Tree 12 := .close 29 0x51bab1a5a1949183b563b372936265329271a1505120a0b89286a8b57285758372837183b5635382b082508280628152b8328632b1328132b032
private theorem box12112_28_gram742_checked : box12112_28_gram742.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram741_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram742_run (by decide +kernel)

private def box12112_28_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram741_right.bind (run row12112Orientation.signs 6 0xb263b372b263b37272855082))).map Grid.toRows)
private def box12112_28_gram743_run0 : Option (Grid 12) := box12112_28_gram743_run0Rows.map Grid.ofRows
private theorem box12112_28_gram743_run0_eq : (box12112_28_gram741_right.bind (run row12112Orientation.signs 6 0xb263b372b263b37272855082)) = box12112_28_gram743_run0 := by decide +kernel

private theorem box12112_28_gram743_run : box12112_28_gram741_right.bind (run row12112Orientation.signs 6 0xb263b372b263b37272855082) = box12112_28_gram743_run0 :=
  box12112_28_gram743_run0_eq

private def box12112_28_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram743_run0 0 0 2 3 (47138781770448) false).map Grid.toRows)
private def box12112_28_gram743_left : Option (Grid 12) := box12112_28_gram743_leftRows.map Grid.ofRows
private theorem box12112_28_gram743_left_eq : splitChild? row12112Orientation.signs box12112_28_gram743_run0 0 0 2 3 (47138781770448) false = box12112_28_gram743_left := by decide +kernel

private def box12112_28_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram743_run0 0 0 2 3 (47138781770448) true).map Grid.toRows)
private def box12112_28_gram743_right : Option (Grid 12) := box12112_28_gram743_rightRows.map Grid.ofRows
private theorem box12112_28_gram743_right_eq : splitChild? row12112Orientation.signs box12112_28_gram743_run0 0 0 2 3 (47138781770448) true = box12112_28_gram743_right := by decide +kernel

private def box12112_28_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram743_left.bind (run row12112Orientation.signs 32 0xa154a1b2a152543254b1a2b142b15461a2514251b521532154ba51bab1a5b563b372a152b132a2b1a150a0b8a8b5b1a5a194b563b263b3729162a0528052b8326532b13261325132b032503292712130))).map Grid.toRows)
private def box12112_28_gram744_run0 : Option (Grid 12) := box12112_28_gram744_run0Rows.map Grid.ofRows
private theorem box12112_28_gram744_run0_eq : (box12112_28_gram743_left.bind (run row12112Orientation.signs 32 0xa154a1b2a152543254b1a2b142b15461a2514251b521532154ba51bab1a5b563b372a152b132a2b1a150a0b8a8b5b1a5a194b563b263b3729162a0528052b8326532b13261325132b032503292712130)) = box12112_28_gram744_run0 := by decide +kernel

private def box12112_28_gram744_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram744_run0.bind (run row12112Orientation.signs 8 0xa154a1b2a152543254b1a2b142b15461))).map Grid.toRows)
private def box12112_28_gram744_run32 : Option (Grid 12) := box12112_28_gram744_run32Rows.map Grid.ofRows
private theorem box12112_28_gram744_run32_eq : (box12112_28_gram744_run0.bind (run row12112Orientation.signs 8 0xa154a1b2a152543254b1a2b142b15461)) = box12112_28_gram744_run32 := by decide +kernel

private theorem box12112_28_gram744_run : box12112_28_gram743_left.bind (run row12112Orientation.signs 40 0xa154a1b2a152543254b1a2b142b15461a2514251b521532154ba51bab1a5b563b372a152b132a2b1a150a0b8a8b5b1a5a194b563b263b3729162a0528052b8326532b13261325132b032503292712130) = box12112_28_gram744_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xa154a1b2a152543254b1a2b142b15461a2514251b521532154ba51bab1a5b563b372a152b132a2b1a150a0b8a8b5b1a5a194b563b263b3729162a0528052b8326532b13261325132b032503292712130 box12112_28_gram744_run0_eq (box12112_28_gram744_run32_eq)

def box12112_28_gram744 : Tree 12 := .close 40 0xa154a1b2a152543254b1a2b142b15461a2514251b521532154ba51bab1a5b563b372a152b132a2b1a150a0b8a8b5b1a5a194b563b263b3729162a0528052b8326532b13261325132b032503292712130
private theorem box12112_28_gram744_checked : box12112_28_gram744.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram743_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram744_run (by decide +kernel)

private def box12112_28_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram743_right.bind (run row12112Orientation.signs 12 0x51bab1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_28_gram745_run0 : Option (Grid 12) := box12112_28_gram745_run0Rows.map Grid.ofRows
private theorem box12112_28_gram745_run0_eq : (box12112_28_gram743_right.bind (run row12112Orientation.signs 12 0x51bab1a5a1949183b56393626532b1328132513292712130)) = box12112_28_gram745_run0 := by decide +kernel

private theorem box12112_28_gram745_run : box12112_28_gram743_right.bind (run row12112Orientation.signs 12 0x51bab1a5a1949183b56393626532b1328132513292712130) = box12112_28_gram745_run0 :=
  box12112_28_gram745_run0_eq

def box12112_28_gram745 : Tree 12 := .close 12 0x51bab1a5a1949183b56393626532b1328132513292712130
private theorem box12112_28_gram745_checked : box12112_28_gram745.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram743_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram745_run (by decide +kernel)

def box12112_28_gram743 : Tree 12 := .split 6 0xb263b372b263b37272855082 2 3 (47138781770448) box12112_28_gram744 box12112_28_gram745
private theorem box12112_28_gram743_checked : box12112_28_gram743.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram741_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram743_run box12112_28_gram743_left_eq box12112_28_gram743_right_eq box12112_28_gram744_checked box12112_28_gram745_checked

def box12112_28_gram741 : Tree 12 := .split 16 0xb372b263b372b263b372b263b063b372a0528673b2635063b372763265326032 2 8 (-152780222060812) box12112_28_gram742 box12112_28_gram743
private theorem box12112_28_gram741_checked : box12112_28_gram741.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram740_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram741_run box12112_28_gram741_left_eq box12112_28_gram741_right_eq box12112_28_gram742_checked box12112_28_gram743_checked

private def box12112_28_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram740_right.bind (run row12112Orientation.signs 1 0xb372))).map Grid.toRows)
private def box12112_28_gram746_run0 : Option (Grid 12) := box12112_28_gram746_run0Rows.map Grid.ofRows
private theorem box12112_28_gram746_run0_eq : (box12112_28_gram740_right.bind (run row12112Orientation.signs 1 0xb372)) = box12112_28_gram746_run0 := by decide +kernel

private theorem box12112_28_gram746_run : box12112_28_gram740_right.bind (run row12112Orientation.signs 1 0xb372) = box12112_28_gram746_run0 :=
  box12112_28_gram746_run0_eq

private def box12112_28_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram746_run0 0 0 2 8 (-152780222060812) false).map Grid.toRows)
private def box12112_28_gram746_left : Option (Grid 12) := box12112_28_gram746_leftRows.map Grid.ofRows
private theorem box12112_28_gram746_left_eq : splitChild? row12112Orientation.signs box12112_28_gram746_run0 0 0 2 8 (-152780222060812) false = box12112_28_gram746_left := by decide +kernel

private def box12112_28_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram746_run0 0 0 2 8 (-152780222060812) true).map Grid.toRows)
private def box12112_28_gram746_right : Option (Grid 12) := box12112_28_gram746_rightRows.map Grid.ofRows
private theorem box12112_28_gram746_right_eq : splitChild? row12112Orientation.signs box12112_28_gram746_run0 0 0 2 8 (-152780222060812) true = box12112_28_gram746_right := by decide +kernel

private def box12112_28_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram746_left.bind (run row12112Orientation.signs 19 0xa2b8a8b5b563b263b872b372b263b372b263b372b263728575837283718353828152b8328132))).map Grid.toRows)
private def box12112_28_gram747_run0 : Option (Grid 12) := box12112_28_gram747_run0Rows.map Grid.ofRows
private theorem box12112_28_gram747_run0_eq : (box12112_28_gram746_left.bind (run row12112Orientation.signs 19 0xa2b8a8b5b563b263b872b372b263b372b263b372b263728575837283718353828152b8328132)) = box12112_28_gram747_run0 := by decide +kernel

private theorem box12112_28_gram747_run : box12112_28_gram746_left.bind (run row12112Orientation.signs 19 0xa2b8a8b5b563b263b872b372b263b372b263b372b263728575837283718353828152b8328132) = box12112_28_gram747_run0 :=
  box12112_28_gram747_run0_eq

private def box12112_28_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram747_run0 0 0 2 3 (47138781770448) false).map Grid.toRows)
private def box12112_28_gram747_left : Option (Grid 12) := box12112_28_gram747_leftRows.map Grid.ofRows
private theorem box12112_28_gram747_left_eq : splitChild? row12112Orientation.signs box12112_28_gram747_run0 0 0 2 3 (47138781770448) false = box12112_28_gram747_left := by decide +kernel

private def box12112_28_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram747_run0 0 0 2 3 (47138781770448) true).map Grid.toRows)
private def box12112_28_gram747_right : Option (Grid 12) := box12112_28_gram747_rightRows.map Grid.ofRows
private theorem box12112_28_gram747_right_eq : splitChild? row12112Orientation.signs box12112_28_gram747_run0 0 0 2 3 (47138781770448) true = box12112_28_gram747_right := by decide +kernel

private def box12112_28_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram747_left.bind (run row12112Orientation.signs 15 0x51bab1a5a1949183b5635382b3729362a1526532b1328132513292712130))).map Grid.toRows)
private def box12112_28_gram748_run0 : Option (Grid 12) := box12112_28_gram748_run0Rows.map Grid.ofRows
private theorem box12112_28_gram748_run0_eq : (box12112_28_gram747_left.bind (run row12112Orientation.signs 15 0x51bab1a5a1949183b5635382b3729362a1526532b1328132513292712130)) = box12112_28_gram748_run0 := by decide +kernel

private theorem box12112_28_gram748_run : box12112_28_gram747_left.bind (run row12112Orientation.signs 15 0x51bab1a5a1949183b5635382b3729362a1526532b1328132513292712130) = box12112_28_gram748_run0 :=
  box12112_28_gram748_run0_eq

def box12112_28_gram748 : Tree 12 := .close 15 0x51bab1a5a1949183b5635382b3729362a1526532b1328132513292712130
private theorem box12112_28_gram748_checked : box12112_28_gram748.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram747_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram748_run (by decide +kernel)

private def box12112_28_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram747_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram749_run0 : Option (Grid 12) := box12112_28_gram749_run0Rows.map Grid.ofRows
private theorem box12112_28_gram749_run0_eq : (box12112_28_gram747_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram749_run0 := by decide +kernel

private theorem box12112_28_gram749_run : box12112_28_gram747_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram749_run0 :=
  box12112_28_gram749_run0_eq

def box12112_28_gram749 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram749_checked : box12112_28_gram749.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram747_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram749_run (by decide +kernel)

def box12112_28_gram747 : Tree 12 := .split 19 0xa2b8a8b5b563b263b872b372b263b372b263b372b263728575837283718353828152b8328132 2 3 (47138781770448) box12112_28_gram748 box12112_28_gram749
private theorem box12112_28_gram747_checked : box12112_28_gram747.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram746_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram747_run box12112_28_gram747_left_eq box12112_28_gram747_right_eq box12112_28_gram748_checked box12112_28_gram749_checked

private def box12112_28_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram746_right.bind (run row12112Orientation.signs 6 0xb263b372b263b372b2637285))).map Grid.toRows)
private def box12112_28_gram750_run0 : Option (Grid 12) := box12112_28_gram750_run0Rows.map Grid.ofRows
private theorem box12112_28_gram750_run0_eq : (box12112_28_gram746_right.bind (run row12112Orientation.signs 6 0xb263b372b263b372b2637285)) = box12112_28_gram750_run0 := by decide +kernel

private theorem box12112_28_gram750_run : box12112_28_gram746_right.bind (run row12112Orientation.signs 6 0xb263b372b263b372b2637285) = box12112_28_gram750_run0 :=
  box12112_28_gram750_run0_eq

private def box12112_28_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram750_run0 0 0 2 3 (47138781770448) false).map Grid.toRows)
private def box12112_28_gram750_left : Option (Grid 12) := box12112_28_gram750_leftRows.map Grid.ofRows
private theorem box12112_28_gram750_left_eq : splitChild? row12112Orientation.signs box12112_28_gram750_run0 0 0 2 3 (47138781770448) false = box12112_28_gram750_left := by decide +kernel

private def box12112_28_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram750_run0 0 0 2 3 (47138781770448) true).map Grid.toRows)
private def box12112_28_gram750_right : Option (Grid 12) := box12112_28_gram750_rightRows.map Grid.ofRows
private theorem box12112_28_gram750_right_eq : splitChild? row12112Orientation.signs box12112_28_gram750_run0 0 0 2 3 (47138781770448) true = box12112_28_gram750_right := by decide +kernel

private def box12112_28_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram750_left.bind (run row12112Orientation.signs 20 0x51bab1a5b563b372a152b132a2b1b321b1a5a194b563b263b37291626532b1326132513292712130))).map Grid.toRows)
private def box12112_28_gram751_run0 : Option (Grid 12) := box12112_28_gram751_run0Rows.map Grid.ofRows
private theorem box12112_28_gram751_run0_eq : (box12112_28_gram750_left.bind (run row12112Orientation.signs 20 0x51bab1a5b563b372a152b132a2b1b321b1a5a194b563b263b37291626532b1326132513292712130)) = box12112_28_gram751_run0 := by decide +kernel

private theorem box12112_28_gram751_run : box12112_28_gram750_left.bind (run row12112Orientation.signs 20 0x51bab1a5b563b372a152b132a2b1b321b1a5a194b563b263b37291626532b1326132513292712130) = box12112_28_gram751_run0 :=
  box12112_28_gram751_run0_eq

def box12112_28_gram751 : Tree 12 := .close 20 0x51bab1a5b563b372a152b132a2b1b321b1a5a194b563b263b37291626532b1326132513292712130
private theorem box12112_28_gram751_checked : box12112_28_gram751.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram750_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram751_run (by decide +kernel)

private def box12112_28_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram750_right.bind (run row12112Orientation.signs 12 0x51baa152a2b1b1a5a194b5639162b1326132513292712130))).map Grid.toRows)
private def box12112_28_gram752_run0 : Option (Grid 12) := box12112_28_gram752_run0Rows.map Grid.ofRows
private theorem box12112_28_gram752_run0_eq : (box12112_28_gram750_right.bind (run row12112Orientation.signs 12 0x51baa152a2b1b1a5a194b5639162b1326132513292712130)) = box12112_28_gram752_run0 := by decide +kernel

private theorem box12112_28_gram752_run : box12112_28_gram750_right.bind (run row12112Orientation.signs 12 0x51baa152a2b1b1a5a194b5639162b1326132513292712130) = box12112_28_gram752_run0 :=
  box12112_28_gram752_run0_eq

def box12112_28_gram752 : Tree 12 := .close 12 0x51baa152a2b1b1a5a194b5639162b1326132513292712130
private theorem box12112_28_gram752_checked : box12112_28_gram752.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram750_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram752_run (by decide +kernel)

def box12112_28_gram750 : Tree 12 := .split 6 0xb263b372b263b372b2637285 2 3 (47138781770448) box12112_28_gram751 box12112_28_gram752
private theorem box12112_28_gram750_checked : box12112_28_gram750.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram746_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram750_run box12112_28_gram750_left_eq box12112_28_gram750_right_eq box12112_28_gram751_checked box12112_28_gram752_checked

def box12112_28_gram746 : Tree 12 := .split 1 0xb372 2 8 (-152780222060812) box12112_28_gram747 box12112_28_gram750
private theorem box12112_28_gram746_checked : box12112_28_gram746.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram740_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram746_run box12112_28_gram746_left_eq box12112_28_gram746_right_eq box12112_28_gram747_checked box12112_28_gram750_checked

def box12112_28_gram740 : Tree 12 := .split 9 0x728575327285752172857283b16251322130 3 6 (56241106166754) box12112_28_gram741 box12112_28_gram746
private theorem box12112_28_gram740_checked : box12112_28_gram740.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram726_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram740_run box12112_28_gram740_left_eq box12112_28_gram740_right_eq box12112_28_gram741_checked box12112_28_gram746_checked

def box12112_28_gram726 : Tree 12 := .split 0 0x0 2 3 (41018641933202) box12112_28_gram727 box12112_28_gram740
private theorem box12112_28_gram726_checked : box12112_28_gram726.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram725_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram726_run box12112_28_gram726_left_eq box12112_28_gram726_right_eq box12112_28_gram727_checked box12112_28_gram740_checked

private def box12112_28_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram725_right.bind (run row12112Orientation.signs 2 0xb1737285))).map Grid.toRows)
private def box12112_28_gram753_run0 : Option (Grid 12) := box12112_28_gram753_run0Rows.map Grid.ofRows
private theorem box12112_28_gram753_run0_eq : (box12112_28_gram725_right.bind (run row12112Orientation.signs 2 0xb1737285)) = box12112_28_gram753_run0 := by decide +kernel

private theorem box12112_28_gram753_run : box12112_28_gram725_right.bind (run row12112Orientation.signs 2 0xb1737285) = box12112_28_gram753_run0 :=
  box12112_28_gram753_run0_eq

private def box12112_28_gram753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram753_run0 0 0 2 3 (41018641933202) false).map Grid.toRows)
private def box12112_28_gram753_left : Option (Grid 12) := box12112_28_gram753_leftRows.map Grid.ofRows
private theorem box12112_28_gram753_left_eq : splitChild? row12112Orientation.signs box12112_28_gram753_run0 0 0 2 3 (41018641933202) false = box12112_28_gram753_left := by decide +kernel

private def box12112_28_gram753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram753_run0 0 0 2 3 (41018641933202) true).map Grid.toRows)
private def box12112_28_gram753_right : Option (Grid 12) := box12112_28_gram753_rightRows.map Grid.ofRows
private theorem box12112_28_gram753_right_eq : splitChild? row12112Orientation.signs box12112_28_gram753_run0 0 0 2 3 (41018641933202) true = box12112_28_gram753_right := by decide +kernel

private def box12112_28_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram753_left.bind (run row12112Orientation.signs 32 0x51bab532a1325132a2b8a3865386a186a8b5a3b5a265b863b563b263b3726532b1328132a3b65386a685b26381636382b37286327283b26372638652653261322130))).map Grid.toRows)
private def box12112_28_gram754_run0 : Option (Grid 12) := box12112_28_gram754_run0Rows.map Grid.ofRows
private theorem box12112_28_gram754_run0_eq : (box12112_28_gram753_left.bind (run row12112Orientation.signs 32 0x51bab532a1325132a2b8a3865386a186a8b5a3b5a265b863b563b263b3726532b1328132a3b65386a685b26381636382b37286327283b26372638652653261322130)) = box12112_28_gram754_run0 := by decide +kernel

private def box12112_28_gram754_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram754_run0.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_28_gram754_run32 : Option (Grid 12) := box12112_28_gram754_run32Rows.map Grid.ofRows
private theorem box12112_28_gram754_run32_eq : (box12112_28_gram754_run0.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_28_gram754_run32 := by decide +kernel

private theorem box12112_28_gram754_run : box12112_28_gram753_left.bind (run row12112Orientation.signs 33 0x51bab532a1325132a2b8a3865386a186a8b5a3b5a265b863b563b263b3726532b1328132a3b65386a685b26381636382b37286327283b26372638652653261322130) = box12112_28_gram754_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51bab532a1325132a2b8a3865386a186a8b5a3b5a265b863b563b263b3726532b1328132a3b65386a685b26381636382b37286327283b26372638652653261322130 box12112_28_gram754_run0_eq (box12112_28_gram754_run32_eq)

def box12112_28_gram754 : Tree 12 := .close 33 0x51bab532a1325132a2b8a3865386a186a8b5a3b5a265b863b563b263b3726532b1328132a3b65386a685b26381636382b37286327283b26372638652653261322130
private theorem box12112_28_gram754_checked : box12112_28_gram754.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram753_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram754_run (by decide +kernel)

private def box12112_28_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram753_right.bind (run row12112Orientation.signs 9 0xb372b263b372728372857563653251322130))).map Grid.toRows)
private def box12112_28_gram755_run0 : Option (Grid 12) := box12112_28_gram755_run0Rows.map Grid.ofRows
private theorem box12112_28_gram755_run0_eq : (box12112_28_gram753_right.bind (run row12112Orientation.signs 9 0xb372b263b372728372857563653251322130)) = box12112_28_gram755_run0 := by decide +kernel

private theorem box12112_28_gram755_run : box12112_28_gram753_right.bind (run row12112Orientation.signs 9 0xb372b263b372728372857563653251322130) = box12112_28_gram755_run0 :=
  box12112_28_gram755_run0_eq

private def box12112_28_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram755_run0 0 0 3 6 (56241106166754) false).map Grid.toRows)
private def box12112_28_gram755_left : Option (Grid 12) := box12112_28_gram755_leftRows.map Grid.ofRows
private theorem box12112_28_gram755_left_eq : splitChild? row12112Orientation.signs box12112_28_gram755_run0 0 0 3 6 (56241106166754) false = box12112_28_gram755_left := by decide +kernel

private def box12112_28_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram755_run0 0 0 3 6 (56241106166754) true).map Grid.toRows)
private def box12112_28_gram755_right : Option (Grid 12) := box12112_28_gram755_rightRows.map Grid.ofRows
private theorem box12112_28_gram755_right_eq : splitChild? row12112Orientation.signs box12112_28_gram755_run0 0 0 3 6 (56241106166754) true = box12112_28_gram755_right := by decide +kernel

private def box12112_28_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram755_left.bind (run row12112Orientation.signs 24 0xa632b132a3b5b563a3b6a6b2b372a285b2638163b372a8b58673b863b563b263b372b2637263a2657683763265326132))).map Grid.toRows)
private def box12112_28_gram756_run0 : Option (Grid 12) := box12112_28_gram756_run0Rows.map Grid.ofRows
private theorem box12112_28_gram756_run0_eq : (box12112_28_gram755_left.bind (run row12112Orientation.signs 24 0xa632b132a3b5b563a3b6a6b2b372a285b2638163b372a8b58673b863b563b263b372b2637263a2657683763265326132)) = box12112_28_gram756_run0 := by decide +kernel

private theorem box12112_28_gram756_run : box12112_28_gram755_left.bind (run row12112Orientation.signs 24 0xa632b132a3b5b563a3b6a6b2b372a285b2638163b372a8b58673b863b563b263b372b2637263a2657683763265326132) = box12112_28_gram756_run0 :=
  box12112_28_gram756_run0_eq

private def box12112_28_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram756_run0 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram756_left : Option (Grid 12) := box12112_28_gram756_leftRows.map Grid.ofRows
private theorem box12112_28_gram756_left_eq : splitChild? row12112Orientation.signs box12112_28_gram756_run0 0 0 2 8 (-130234429369521) false = box12112_28_gram756_left := by decide +kernel

private def box12112_28_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram756_run0 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram756_right : Option (Grid 12) := box12112_28_gram756_rightRows.map Grid.ofRows
private theorem box12112_28_gram756_right_eq : splitChild? row12112Orientation.signs box12112_28_gram756_run0 0 0 2 8 (-130234429369521) true = box12112_28_gram756_right := by decide +kernel

private def box12112_28_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram756_left.bind (run row12112Orientation.signs 6 0xa152b37292867283a2535382))).map Grid.toRows)
private def box12112_28_gram757_run0 : Option (Grid 12) := box12112_28_gram757_run0Rows.map Grid.ofRows
private theorem box12112_28_gram757_run0_eq : (box12112_28_gram756_left.bind (run row12112Orientation.signs 6 0xa152b37292867283a2535382)) = box12112_28_gram757_run0 := by decide +kernel

private theorem box12112_28_gram757_run : box12112_28_gram756_left.bind (run row12112Orientation.signs 6 0xa152b37292867283a2535382) = box12112_28_gram757_run0 :=
  box12112_28_gram757_run0_eq

private def box12112_28_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram757_run0 0 0 2 3 (47138781770448) false).map Grid.toRows)
private def box12112_28_gram757_left : Option (Grid 12) := box12112_28_gram757_leftRows.map Grid.ofRows
private theorem box12112_28_gram757_left_eq : splitChild? row12112Orientation.signs box12112_28_gram757_run0 0 0 2 3 (47138781770448) false = box12112_28_gram757_left := by decide +kernel

private def box12112_28_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram757_run0 0 0 2 3 (47138781770448) true).map Grid.toRows)
private def box12112_28_gram757_right : Option (Grid 12) := box12112_28_gram757_rightRows.map Grid.ofRows
private theorem box12112_28_gram757_right_eq : splitChild? row12112Orientation.signs box12112_28_gram757_run0 0 0 2 3 (47138781770448) true = box12112_28_gram757_right := by decide +kernel

private def box12112_28_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram757_left.bind (run row12112Orientation.signs 13 0xb1a5a194b56353825182b37291626532b1328132613251322130))).map Grid.toRows)
private def box12112_28_gram758_run0 : Option (Grid 12) := box12112_28_gram758_run0Rows.map Grid.ofRows
private theorem box12112_28_gram758_run0_eq : (box12112_28_gram757_left.bind (run row12112Orientation.signs 13 0xb1a5a194b56353825182b37291626532b1328132613251322130)) = box12112_28_gram758_run0 := by decide +kernel

private theorem box12112_28_gram758_run : box12112_28_gram757_left.bind (run row12112Orientation.signs 13 0xb1a5a194b56353825182b37291626532b1328132613251322130) = box12112_28_gram758_run0 :=
  box12112_28_gram758_run0_eq

def box12112_28_gram758 : Tree 12 := .close 13 0xb1a5a194b56353825182b37291626532b1328132613251322130
private theorem box12112_28_gram758_checked : box12112_28_gram758.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram757_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram758_run (by decide +kernel)

private def box12112_28_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram757_right.bind (run row12112Orientation.signs 8 0x51bab1a5a194b5639162613251322130))).map Grid.toRows)
private def box12112_28_gram759_run0 : Option (Grid 12) := box12112_28_gram759_run0Rows.map Grid.ofRows
private theorem box12112_28_gram759_run0_eq : (box12112_28_gram757_right.bind (run row12112Orientation.signs 8 0x51bab1a5a194b5639162613251322130)) = box12112_28_gram759_run0 := by decide +kernel

private theorem box12112_28_gram759_run : box12112_28_gram757_right.bind (run row12112Orientation.signs 8 0x51bab1a5a194b5639162613251322130) = box12112_28_gram759_run0 :=
  box12112_28_gram759_run0_eq

def box12112_28_gram759 : Tree 12 := .close 8 0x51bab1a5a194b5639162613251322130
private theorem box12112_28_gram759_checked : box12112_28_gram759.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram757_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram759_run (by decide +kernel)

def box12112_28_gram757 : Tree 12 := .split 6 0xa152b37292867283a2535382 2 3 (47138781770448) box12112_28_gram758 box12112_28_gram759
private theorem box12112_28_gram757_checked : box12112_28_gram757.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram756_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram757_run box12112_28_gram757_left_eq box12112_28_gram757_right_eq box12112_28_gram758_checked box12112_28_gram759_checked

private def box12112_28_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram756_right.bind (run row12112Orientation.signs 18 0x8153815281328251532151ba5386a1865186a8b5b1a5b5635382a1825182b83286328132))).map Grid.toRows)
private def box12112_28_gram760_run0 : Option (Grid 12) := box12112_28_gram760_run0Rows.map Grid.ofRows
private theorem box12112_28_gram760_run0_eq : (box12112_28_gram756_right.bind (run row12112Orientation.signs 18 0x8153815281328251532151ba5386a1865186a8b5b1a5b5635382a1825182b83286328132)) = box12112_28_gram760_run0 := by decide +kernel

private theorem box12112_28_gram760_run : box12112_28_gram756_right.bind (run row12112Orientation.signs 18 0x8153815281328251532151ba5386a1865186a8b5b1a5b5635382a1825182b83286328132) = box12112_28_gram760_run0 :=
  box12112_28_gram760_run0_eq

def box12112_28_gram760 : Tree 12 := .close 18 0x8153815281328251532151ba5386a1865186a8b5b1a5b5635382a1825182b83286328132
private theorem box12112_28_gram760_checked : box12112_28_gram760.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram756_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram760_run (by decide +kernel)

def box12112_28_gram756 : Tree 12 := .split 24 0xa632b132a3b5b563a3b6a6b2b372a285b2638163b372a8b58673b863b563b263b372b2637263a2657683763265326132 2 8 (-130234429369521) box12112_28_gram757 box12112_28_gram760
private theorem box12112_28_gram756_checked : box12112_28_gram756.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram755_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram756_run box12112_28_gram756_left_eq box12112_28_gram756_right_eq box12112_28_gram757_checked box12112_28_gram760_checked

private def box12112_28_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram755_right.bind (run row12112Orientation.signs 24 0xb132b2638163b372a152a2b8a8b5b863b563b263b372b832a3b6b2637263a6b2b37276838673b2637263763265326132))).map Grid.toRows)
private def box12112_28_gram761_run0 : Option (Grid 12) := box12112_28_gram761_run0Rows.map Grid.ofRows
private theorem box12112_28_gram761_run0_eq : (box12112_28_gram755_right.bind (run row12112Orientation.signs 24 0xb132b2638163b372a152a2b8a8b5b863b563b263b372b832a3b6b2637263a6b2b37276838673b2637263763265326132)) = box12112_28_gram761_run0 := by decide +kernel

private theorem box12112_28_gram761_run : box12112_28_gram755_right.bind (run row12112Orientation.signs 24 0xb132b2638163b372a152a2b8a8b5b863b563b263b372b832a3b6b2637263a6b2b37276838673b2637263763265326132) = box12112_28_gram761_run0 :=
  box12112_28_gram761_run0_eq

private def box12112_28_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram761_run0 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram761_left : Option (Grid 12) := box12112_28_gram761_leftRows.map Grid.ofRows
private theorem box12112_28_gram761_left_eq : splitChild? row12112Orientation.signs box12112_28_gram761_run0 0 0 2 8 (-130234429369521) false = box12112_28_gram761_left := by decide +kernel

private def box12112_28_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram761_run0 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram761_right : Option (Grid 12) := box12112_28_gram761_rightRows.map Grid.ofRows
private theorem box12112_28_gram761_right_eq : splitChild? row12112Orientation.signs box12112_28_gram761_run0 0 0 2 8 (-130234429369521) true = box12112_28_gram761_right := by decide +kernel

private def box12112_28_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram761_left.bind (run row12112Orientation.signs 32 0xb1a4b432a132a34142314310429643b2a13264814031a2b84296a8b5a3b58465b56343b26532648142515496538642a584656532813251326451a2b854969586a38653869286a8b5a285b56381635382b8328632))).map Grid.toRows)
private def box12112_28_gram762_run0 : Option (Grid 12) := box12112_28_gram762_run0Rows.map Grid.ofRows
private theorem box12112_28_gram762_run0_eq : (box12112_28_gram761_left.bind (run row12112Orientation.signs 32 0xb1a4b432a132a34142314310429643b2a13264814031a2b84296a8b5a3b58465b56343b26532648142515496538642a584656532813251326451a2b854969586a38653869286a8b5a285b56381635382b8328632)) = box12112_28_gram762_run0 := by decide +kernel

private def box12112_28_gram762_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram762_run0.bind (run row12112Orientation.signs 10 0xb1a4b432a132a34142314310429643b2a1326481))).map Grid.toRows)
private def box12112_28_gram762_run32 : Option (Grid 12) := box12112_28_gram762_run32Rows.map Grid.ofRows
private theorem box12112_28_gram762_run32_eq : (box12112_28_gram762_run0.bind (run row12112Orientation.signs 10 0xb1a4b432a132a34142314310429643b2a1326481)) = box12112_28_gram762_run32 := by decide +kernel

private theorem box12112_28_gram762_run : box12112_28_gram761_left.bind (run row12112Orientation.signs 42 0xb1a4b432a132a34142314310429643b2a13264814031a2b84296a8b5a3b58465b56343b26532648142515496538642a584656532813251326451a2b854969586a38653869286a8b5a285b56381635382b8328632) = box12112_28_gram762_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb1a4b432a132a34142314310429643b2a13264814031a2b84296a8b5a3b58465b56343b26532648142515496538642a584656532813251326451a2b854969586a38653869286a8b5a285b56381635382b8328632 box12112_28_gram762_run0_eq (box12112_28_gram762_run32_eq)

def box12112_28_gram762 : Tree 12 := .close 42 0xb1a4b432a132a34142314310429643b2a13264814031a2b84296a8b5a3b58465b56343b26532648142515496538642a584656532813251326451a2b854969586a38653869286a8b5a285b56381635382b8328632
private theorem box12112_28_gram762_checked : box12112_28_gram762.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram761_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram762_run (by decide +kernel)

private def box12112_28_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram761_right.bind (run row12112Orientation.signs 13 0x51baa1b8a1865186a8b5b1a5b863b56363825382518286328132))).map Grid.toRows)
private def box12112_28_gram763_run0 : Option (Grid 12) := box12112_28_gram763_run0Rows.map Grid.ofRows
private theorem box12112_28_gram763_run0_eq : (box12112_28_gram761_right.bind (run row12112Orientation.signs 13 0x51baa1b8a1865186a8b5b1a5b863b56363825382518286328132)) = box12112_28_gram763_run0 := by decide +kernel

private theorem box12112_28_gram763_run : box12112_28_gram761_right.bind (run row12112Orientation.signs 13 0x51baa1b8a1865186a8b5b1a5b863b56363825382518286328132) = box12112_28_gram763_run0 :=
  box12112_28_gram763_run0_eq

def box12112_28_gram763 : Tree 12 := .close 13 0x51baa1b8a1865186a8b5b1a5b863b56363825382518286328132
private theorem box12112_28_gram763_checked : box12112_28_gram763.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram761_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram763_run (by decide +kernel)

def box12112_28_gram761 : Tree 12 := .split 24 0xb132b2638163b372a152a2b8a8b5b863b563b263b372b832a3b6b2637263a6b2b37276838673b2637263763265326132 2 8 (-130234429369521) box12112_28_gram762 box12112_28_gram763
private theorem box12112_28_gram761_checked : box12112_28_gram761.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram755_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram761_run box12112_28_gram761_left_eq box12112_28_gram761_right_eq box12112_28_gram762_checked box12112_28_gram763_checked

def box12112_28_gram755 : Tree 12 := .split 9 0xb372b263b372728372857563653251322130 3 6 (56241106166754) box12112_28_gram756 box12112_28_gram761
private theorem box12112_28_gram755_checked : box12112_28_gram755.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram753_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram755_run box12112_28_gram755_left_eq box12112_28_gram755_right_eq box12112_28_gram756_checked box12112_28_gram761_checked

def box12112_28_gram753 : Tree 12 := .split 2 0xb1737285 2 3 (41018641933202) box12112_28_gram754 box12112_28_gram755
private theorem box12112_28_gram753_checked : box12112_28_gram753.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram725_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram753_run box12112_28_gram753_left_eq box12112_28_gram753_right_eq box12112_28_gram754_checked box12112_28_gram755_checked

def box12112_28_gram725 : Tree 12 := .split 7 0x75637683b2635163516265326132 2 8 (-141507325715166) box12112_28_gram726 box12112_28_gram753
theorem box12112_28_gram725_checked : box12112_28_gram725.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram683_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram725_run box12112_28_gram725_left_eq box12112_28_gram725_right_eq box12112_28_gram726_checked box12112_28_gram753_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
