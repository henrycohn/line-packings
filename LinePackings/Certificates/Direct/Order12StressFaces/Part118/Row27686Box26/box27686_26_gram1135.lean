module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1125_right.bind (run row27686Orientation.signs 10 0x21303210217321303210217332102130321075a1))).map Grid.toRows)
private def box27686_26_gram1135_run0 : Option (Grid 12) := box27686_26_gram1135_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1135_run0_eq : (box27686_26_gram1125_right.bind (run row27686Orientation.signs 10 0x21303210217321303210217332102130321075a1)) = box27686_26_gram1135_run0 := by decide +kernel

private theorem box27686_26_gram1135_run : box27686_26_gram1125_right.bind (run row27686Orientation.signs 10 0x21303210217321303210217332102130321075a1) = box27686_26_gram1135_run0 :=
  box27686_26_gram1135_run0_eq

private def box27686_26_gram1135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1135_run0 0 0 3 7 (31898843939491) false).map Grid.toRows)
private def box27686_26_gram1135_left : Option (Grid 12) := box27686_26_gram1135_leftRows.map Grid.ofRows
private theorem box27686_26_gram1135_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1135_run0 0 0 3 7 (31898843939491) false = box27686_26_gram1135_left := by decide +kernel

private def box27686_26_gram1135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1135_run0 0 0 3 7 (31898843939491) true).map Grid.toRows)
private def box27686_26_gram1135_right : Option (Grid 12) := box27686_26_gram1135_rightRows.map Grid.ofRows
private theorem box27686_26_gram1135_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1135_run0 0 0 3 7 (31898843939491) true = box27686_26_gram1135_right := by decide +kernel

private def box27686_26_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1135_left.bind (run row27686Orientation.signs 25 0x81732173703287a12130321085738173217387a1213032108173217321303210213032102173213032102173637287a15371))).map Grid.toRows)
private def box27686_26_gram1136_run0 : Option (Grid 12) := box27686_26_gram1136_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1136_run0_eq : (box27686_26_gram1135_left.bind (run row27686Orientation.signs 25 0x81732173703287a12130321085738173217387a1213032108173217321303210213032102173213032102173637287a15371)) = box27686_26_gram1136_run0 := by decide +kernel

private theorem box27686_26_gram1136_run : box27686_26_gram1135_left.bind (run row27686Orientation.signs 25 0x81732173703287a12130321085738173217387a1213032108173217321303210213032102173213032102173637287a15371) = box27686_26_gram1136_run0 :=
  box27686_26_gram1136_run0_eq

private def box27686_26_gram1136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1136_run0 0 0 1 10 (84273847033508) false).map Grid.toRows)
private def box27686_26_gram1136_left : Option (Grid 12) := box27686_26_gram1136_leftRows.map Grid.ofRows
private theorem box27686_26_gram1136_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1136_run0 0 0 1 10 (84273847033508) false = box27686_26_gram1136_left := by decide +kernel

private def box27686_26_gram1136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1136_run0 0 0 1 10 (84273847033508) true).map Grid.toRows)
private def box27686_26_gram1136_right : Option (Grid 12) := box27686_26_gram1136_rightRows.map Grid.ofRows
private theorem box27686_26_gram1136_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1136_run0 0 0 1 10 (84273847033508) true = box27686_26_gram1136_right := by decide +kernel

private def box27686_26_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1136_left.bind (run row27686Orientation.signs 32 0x53b995b898b6b586b3868576b376637596749574b783978386736352763275326451984096b8638761875286b3766375617580735263763285a186219840638761a5b794b783978382738173763287a184a18471a621984084a7638761a5a685817387a185a1a62186217621632161a5a685527381738073615287a185a1547153718621a273827352738173765387a175a1a471a371))).map Grid.toRows)
private def box27686_26_gram1137_run0 : Option (Grid 12) := box27686_26_gram1137_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1137_run0_eq : (box27686_26_gram1136_left.bind (run row27686Orientation.signs 32 0x53b995b898b6b586b3868576b376637596749574b783978386736352763275326451984096b8638761875286b3766375617580735263763285a186219840638761a5b794b783978382738173763287a184a18471a621984084a7638761a5a685817387a185a1a62186217621632161a5a685527381738073615287a185a1547153718621a273827352738173765387a175a1a471a371)) = box27686_26_gram1137_run0 := by decide +kernel

private def box27686_26_gram1137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1137_run0.bind (run row27686Orientation.signs 32 0x53b995b898b6b586b3868576b376637596749574b783978386736352763275326451984096b8638761875286b3766375617580735263763285a186219840638761a5b794b783978382738173763287a184a18471a621))).map Grid.toRows)
private def box27686_26_gram1137_run32 : Option (Grid 12) := box27686_26_gram1137_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1137_run32_eq : (box27686_26_gram1137_run0.bind (run row27686Orientation.signs 32 0x53b995b898b6b586b3868576b376637596749574b783978386736352763275326451984096b8638761875286b3766375617580735263763285a186219840638761a5b794b783978382738173763287a184a18471a621)) = box27686_26_gram1137_run32 := by decide +kernel

private def box27686_26_gram1137_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1137_run32.bind (run row27686Orientation.signs 11 0x53b995b898b6b586b3868576b376637596749574b783))).map Grid.toRows)
private def box27686_26_gram1137_run64 : Option (Grid 12) := box27686_26_gram1137_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1137_run64_eq : (box27686_26_gram1137_run32.bind (run row27686Orientation.signs 11 0x53b995b898b6b586b3868576b376637596749574b783)) = box27686_26_gram1137_run64 := by decide +kernel

private theorem box27686_26_gram1137_run : box27686_26_gram1136_left.bind (run row27686Orientation.signs 75 0x53b995b898b6b586b3868576b376637596749574b783978386736352763275326451984096b8638761875286b3766375617580735263763285a186219840638761a5b794b783978382738173763287a184a18471a621984084a7638761a5a685817387a185a1a62186217621632161a5a685527381738073615287a185a1547153718621a273827352738173765387a175a1a471a371) = box27686_26_gram1137_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x53b995b898b6b586b3868576b376637596749574b783978386736352763275326451984096b8638761875286b3766375617580735263763285a186219840638761a5b794b783978382738173763287a184a18471a621984084a7638761a5a685817387a185a1a62186217621632161a5a685527381738073615287a185a1547153718621a273827352738173765387a175a1a471a371 box27686_26_gram1137_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x53b995b898b6b586b3868576b376637596749574b783978386736352763275326451984096b8638761875286b3766375617580735263763285a186219840638761a5b794b783978382738173763287a184a18471a621 box27686_26_gram1137_run32_eq (box27686_26_gram1137_run64_eq))

def box27686_26_gram1137 : Tree 12 := .close 75 0x53b995b898b6b586b3868576b376637596749574b783978386736352763275326451984096b8638761875286b3766375617580735263763285a186219840638761a5b794b783978382738173763287a184a18471a621984084a7638761a5a685817387a185a1a62186217621632161a5a685527381738073615287a185a1547153718621a273827352738173765387a175a1a471a371
private theorem box27686_26_gram1137_checked : box27686_26_gram1137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1136_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1137_run (by decide +kernel)

private def box27686_26_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1136_right.bind (run row27686Orientation.signs 32 0x63b861a5b352a681a6218621b58661a5b283b352a681a6218621984084a7b58661a5b2838273b35287a1a681a6218621b58661a5b283b35285a1a681a6218621b58661a5b2838273b352a681b281a6218621b58661a5b1838173807387a185a1a681a621862161a58273817387a1a681a62161a5a685b165817387a185a1a621b58661a58173a621862161a5a68587a185a1a621862161a5a68552738173615287a185a15371a273827352738173765387a175a1a471a371))).map Grid.toRows)
private def box27686_26_gram1138_run0 : Option (Grid 12) := box27686_26_gram1138_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1138_run0_eq : (box27686_26_gram1136_right.bind (run row27686Orientation.signs 32 0x63b861a5b352a681a6218621b58661a5b283b352a681a6218621984084a7b58661a5b2838273b35287a1a681a6218621b58661a5b283b35285a1a681a6218621b58661a5b2838273b352a681b281a6218621b58661a5b1838173807387a185a1a681a621862161a58273817387a1a681a62161a5a685b165817387a185a1a621b58661a58173a621862161a5a68587a185a1a621862161a5a68552738173615287a185a15371a273827352738173765387a175a1a471a371)) = box27686_26_gram1138_run0 := by decide +kernel

private def box27686_26_gram1138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1138_run0.bind (run row27686Orientation.signs 32 0x63b861a5b352a681a6218621b58661a5b283b352a681a6218621984084a7b58661a5b2838273b35287a1a681a6218621b58661a5b283b35285a1a681a6218621b58661a5b2838273b352a681b281a6218621b58661a5b1838173807387a185a1a681a621862161a58273817387a1a681a62161a5a685b165))).map Grid.toRows)
private def box27686_26_gram1138_run32 : Option (Grid 12) := box27686_26_gram1138_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1138_run32_eq : (box27686_26_gram1138_run0.bind (run row27686Orientation.signs 32 0x63b861a5b352a681a6218621b58661a5b283b352a681a6218621984084a7b58661a5b2838273b35287a1a681a6218621b58661a5b283b35285a1a681a6218621b58661a5b2838273b352a681b281a6218621b58661a5b1838173807387a185a1a681a621862161a58273817387a1a681a62161a5a685b165)) = box27686_26_gram1138_run32 := by decide +kernel

private def box27686_26_gram1138_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1138_run32.bind (run row27686Orientation.signs 28 0x63b861a5b352a681a6218621b58661a5b283b352a681a6218621984084a7b58661a5b2838273b35287a1a681a6218621b58661a5b283b352))).map Grid.toRows)
private def box27686_26_gram1138_run64 : Option (Grid 12) := box27686_26_gram1138_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1138_run64_eq : (box27686_26_gram1138_run32.bind (run row27686Orientation.signs 28 0x63b861a5b352a681a6218621b58661a5b283b352a681a6218621984084a7b58661a5b2838273b35287a1a681a6218621b58661a5b283b352)) = box27686_26_gram1138_run64 := by decide +kernel

private theorem box27686_26_gram1138_run : box27686_26_gram1136_right.bind (run row27686Orientation.signs 92 0x63b861a5b352a681a6218621b58661a5b283b352a681a6218621984084a7b58661a5b2838273b35287a1a681a6218621b58661a5b283b35285a1a681a6218621b58661a5b2838273b352a681b281a6218621b58661a5b1838173807387a185a1a681a621862161a58273817387a1a681a62161a5a685b165817387a185a1a621b58661a58173a621862161a5a68587a185a1a621862161a5a68552738173615287a185a15371a273827352738173765387a175a1a471a371) = box27686_26_gram1138_run64 :=
  run_from_eq row27686Orientation.signs 32 60 0x63b861a5b352a681a6218621b58661a5b283b352a681a6218621984084a7b58661a5b2838273b35287a1a681a6218621b58661a5b283b35285a1a681a6218621b58661a5b2838273b352a681b281a6218621b58661a5b1838173807387a185a1a681a621862161a58273817387a1a681a62161a5a685b165817387a185a1a621b58661a58173a621862161a5a68587a185a1a621862161a5a68552738173615287a185a15371a273827352738173765387a175a1a471a371 box27686_26_gram1138_run0_eq (run_from_eq row27686Orientation.signs 32 28 0x63b861a5b352a681a6218621b58661a5b283b352a681a6218621984084a7b58661a5b2838273b35287a1a681a6218621b58661a5b283b35285a1a681a6218621b58661a5b2838273b352a681b281a6218621b58661a5b1838173807387a185a1a681a621862161a58273817387a1a681a62161a5a685b165 box27686_26_gram1138_run32_eq (box27686_26_gram1138_run64_eq))

private def box27686_26_gram1138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1138_run64 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram1138_left : Option (Grid 12) := box27686_26_gram1138_leftRows.map Grid.ofRows
private theorem box27686_26_gram1138_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1138_run64 0 0 1 7 (-38946335238856) false = box27686_26_gram1138_left := by decide +kernel

private def box27686_26_gram1138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1138_run64 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram1138_right : Option (Grid 12) := box27686_26_gram1138_rightRows.map Grid.ofRows
private theorem box27686_26_gram1138_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1138_run64 0 0 1 7 (-38946335238856) true = box27686_26_gram1138_right := by decide +kernel

private def box27686_26_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1138_left.bind (run row27686Orientation.signs 32 0x409898b69674978380739843763287a184716471437140318621984096b843a7638764a561a582738173763287a184a154a1a681a4715471a37143717031a6218621))).map Grid.toRows)
private def box27686_26_gram1139_run0 : Option (Grid 12) := box27686_26_gram1139_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1139_run0_eq : (box27686_26_gram1138_left.bind (run row27686Orientation.signs 32 0x409898b69674978380739843763287a184716471437140318621984096b843a7638764a561a582738173763287a184a154a1a681a4715471a37143717031a6218621)) = box27686_26_gram1139_run0 := by decide +kernel

private def box27686_26_gram1139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1139_run0.bind (run row27686Orientation.signs 1 0x4098))).map Grid.toRows)
private def box27686_26_gram1139_run32 : Option (Grid 12) := box27686_26_gram1139_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1139_run32_eq : (box27686_26_gram1139_run0.bind (run row27686Orientation.signs 1 0x4098)) = box27686_26_gram1139_run32 := by decide +kernel

private theorem box27686_26_gram1139_run : box27686_26_gram1138_left.bind (run row27686Orientation.signs 33 0x409898b69674978380739843763287a184716471437140318621984096b843a7638764a561a582738173763287a184a154a1a681a4715471a37143717031a6218621) = box27686_26_gram1139_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x409898b69674978380739843763287a184716471437140318621984096b843a7638764a561a582738173763287a184a154a1a681a4715471a37143717031a6218621 box27686_26_gram1139_run0_eq (box27686_26_gram1139_run32_eq)

def box27686_26_gram1139 : Tree 12 := .close 33 0x409898b69674978380739843763287a184716471437140318621984096b843a7638764a561a582738173763287a184a154a1a681a4715471a37143717031a6218621
private theorem box27686_26_gram1139_checked : box27686_26_gram1139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1138_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1139_run (by decide +kernel)

private def box27686_26_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1138_right.bind (run row27686Orientation.signs 26 0x21866175867382737632613287a163212130321063b8b3a6ba86b3766175b78381732173b35287a175a18671a371637153717621))).map Grid.toRows)
private def box27686_26_gram1140_run0 : Option (Grid 12) := box27686_26_gram1140_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1140_run0_eq : (box27686_26_gram1138_right.bind (run row27686Orientation.signs 26 0x21866175867382737632613287a163212130321063b8b3a6ba86b3766175b78381732173b35287a175a18671a371637153717621)) = box27686_26_gram1140_run0 := by decide +kernel

private theorem box27686_26_gram1140_run : box27686_26_gram1138_right.bind (run row27686Orientation.signs 26 0x21866175867382737632613287a163212130321063b8b3a6ba86b3766175b78381732173b35287a175a18671a371637153717621) = box27686_26_gram1140_run0 :=
  box27686_26_gram1140_run0_eq

def box27686_26_gram1140 : Tree 12 := .close 26 0x21866175867382737632613287a163212130321063b8b3a6ba86b3766175b78381732173b35287a175a18671a371637153717621
private theorem box27686_26_gram1140_checked : box27686_26_gram1140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1138_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1140_run (by decide +kernel)

def box27686_26_gram1138 : Tree 12 := .split 92 0x63b861a5b352a681a6218621b58661a5b283b352a681a6218621984084a7b58661a5b2838273b35287a1a681a6218621b58661a5b283b35285a1a681a6218621b58661a5b2838273b352a681b281a6218621b58661a5b1838173807387a185a1a681a621862161a58273817387a1a681a62161a5a685b165817387a185a1a621b58661a58173a621862161a5a68587a185a1a621862161a5a68552738173615287a185a15371a273827352738173765387a175a1a471a371 1 7 (-38946335238856) box27686_26_gram1139 box27686_26_gram1140
private theorem box27686_26_gram1138_checked : box27686_26_gram1138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1136_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1138_run box27686_26_gram1138_left_eq box27686_26_gram1138_right_eq box27686_26_gram1139_checked box27686_26_gram1140_checked

def box27686_26_gram1136 : Tree 12 := .split 25 0x81732173703287a12130321085738173217387a1213032108173217321303210213032102173213032102173637287a15371 1 10 (84273847033508) box27686_26_gram1137 box27686_26_gram1138
private theorem box27686_26_gram1136_checked : box27686_26_gram1136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1135_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1136_run box27686_26_gram1136_left_eq box27686_26_gram1136_right_eq box27686_26_gram1137_checked box27686_26_gram1138_checked

private def box27686_26_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1135_right.bind (run row27686Orientation.signs 13 0x2130321021732130321021732130321021736372537121303210))).map Grid.toRows)
private def box27686_26_gram1141_run0 : Option (Grid 12) := box27686_26_gram1141_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1141_run0_eq : (box27686_26_gram1135_right.bind (run row27686Orientation.signs 13 0x2130321021732130321021732130321021736372537121303210)) = box27686_26_gram1141_run0 := by decide +kernel

private theorem box27686_26_gram1141_run : box27686_26_gram1135_right.bind (run row27686Orientation.signs 13 0x2130321021732130321021732130321021736372537121303210) = box27686_26_gram1141_run0 :=
  box27686_26_gram1141_run0_eq

private def box27686_26_gram1141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1141_run0 0 0 1 10 (84273847033508) false).map Grid.toRows)
private def box27686_26_gram1141_left : Option (Grid 12) := box27686_26_gram1141_leftRows.map Grid.ofRows
private theorem box27686_26_gram1141_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1141_run0 0 0 1 10 (84273847033508) false = box27686_26_gram1141_left := by decide +kernel

private def box27686_26_gram1141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1141_run0 0 0 1 10 (84273847033508) true).map Grid.toRows)
private def box27686_26_gram1141_right : Option (Grid 12) := box27686_26_gram1141_rightRows.map Grid.ofRows
private theorem box27686_26_gram1141_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1141_run0 0 0 1 10 (84273847033508) true = box27686_26_gram1141_right := by decide +kernel

private def box27686_26_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1141_left.bind (run row27686Orientation.signs 16 0x84a7817387a186218273527381737653615287a153715273817387a175a1a471))).map Grid.toRows)
private def box27686_26_gram1142_run0 : Option (Grid 12) := box27686_26_gram1142_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1142_run0_eq : (box27686_26_gram1141_left.bind (run row27686Orientation.signs 16 0x84a7817387a186218273527381737653615287a153715273817387a175a1a471)) = box27686_26_gram1142_run0 := by decide +kernel

private theorem box27686_26_gram1142_run : box27686_26_gram1141_left.bind (run row27686Orientation.signs 16 0x84a7817387a186218273527381737653615287a153715273817387a175a1a471) = box27686_26_gram1142_run0 :=
  box27686_26_gram1142_run0_eq

private def box27686_26_gram1142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1142_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram1142_left : Option (Grid 12) := box27686_26_gram1142_leftRows.map Grid.ofRows
private theorem box27686_26_gram1142_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1142_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram1142_left := by decide +kernel

private def box27686_26_gram1142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1142_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram1142_right : Option (Grid 12) := box27686_26_gram1142_rightRows.map Grid.ofRows
private theorem box27686_26_gram1142_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1142_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram1142_right := by decide +kernel

private def box27686_26_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1142_left.bind (run row27686Orientation.signs 32 0x826186b961a996b896a561a5a685a97495749174a983978385738273a6539843635287a184715471537143718621984043a7827352738173807387a175a184a1a471a37153717031))).map Grid.toRows)
private def box27686_26_gram1143_run0 : Option (Grid 12) := box27686_26_gram1143_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1143_run0_eq : (box27686_26_gram1142_left.bind (run row27686Orientation.signs 32 0x826186b961a996b896a561a5a685a97495749174a983978385738273a6539843635287a184715471537143718621984043a7827352738173807387a175a184a1a471a37153717031)) = box27686_26_gram1143_run0 := by decide +kernel

private def box27686_26_gram1143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1143_run0.bind (run row27686Orientation.signs 4 0x826186b961a996b8))).map Grid.toRows)
private def box27686_26_gram1143_run32 : Option (Grid 12) := box27686_26_gram1143_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1143_run32_eq : (box27686_26_gram1143_run0.bind (run row27686Orientation.signs 4 0x826186b961a996b8)) = box27686_26_gram1143_run32 := by decide +kernel

private theorem box27686_26_gram1143_run : box27686_26_gram1142_left.bind (run row27686Orientation.signs 36 0x826186b961a996b896a561a5a685a97495749174a983978385738273a6539843635287a184715471537143718621984043a7827352738173807387a175a184a1a471a37153717031) = box27686_26_gram1143_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x826186b961a996b896a561a5a685a97495749174a983978385738273a6539843635287a184715471537143718621984043a7827352738173807387a175a184a1a471a37153717031 box27686_26_gram1143_run0_eq (box27686_26_gram1143_run32_eq)

def box27686_26_gram1143 : Tree 12 := .close 36 0x826186b961a996b896a561a5a685a97495749174a983978385738273a6539843635287a184715471537143718621984043a7827352738173807387a175a184a1a471a37153717031
private theorem box27686_26_gram1143_checked : box27686_26_gram1143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1142_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1143_run (by decide +kernel)

private def box27686_26_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1142_right.bind (run row27686Orientation.signs 31 0x87538562865285a1528686738573827352738173635287a185a1537176212130321063a861a5a6858573527381732173a653635287a175a1a37163715371))).map Grid.toRows)
private def box27686_26_gram1144_run0 : Option (Grid 12) := box27686_26_gram1144_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1144_run0_eq : (box27686_26_gram1142_right.bind (run row27686Orientation.signs 31 0x87538562865285a1528686738573827352738173635287a185a1537176212130321063a861a5a6858573527381732173a653635287a175a1a37163715371)) = box27686_26_gram1144_run0 := by decide +kernel

private theorem box27686_26_gram1144_run : box27686_26_gram1142_right.bind (run row27686Orientation.signs 31 0x87538562865285a1528686738573827352738173635287a185a1537176212130321063a861a5a6858573527381732173a653635287a175a1a37163715371) = box27686_26_gram1144_run0 :=
  box27686_26_gram1144_run0_eq

def box27686_26_gram1144 : Tree 12 := .close 31 0x87538562865285a1528686738573827352738173635287a185a1537176212130321063a861a5a6858573527381732173a653635287a175a1a37163715371
private theorem box27686_26_gram1144_checked : box27686_26_gram1144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1142_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1144_run (by decide +kernel)

def box27686_26_gram1142 : Tree 12 := .split 16 0x84a7817387a186218273527381737653615287a153715273817387a175a1a471 1 7 (-38946335238856) box27686_26_gram1143 box27686_26_gram1144
private theorem box27686_26_gram1142_checked : box27686_26_gram1142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1141_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1142_run box27686_26_gram1142_left_eq box27686_26_gram1142_right_eq box27686_26_gram1143_checked box27686_26_gram1144_checked

private def box27686_26_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1141_right.bind (run row27686Orientation.signs 21 0x85a1862184a761a582738173a653635287a1527381737653635287a153715273817387a175a1a471a371))).map Grid.toRows)
private def box27686_26_gram1145_run0 : Option (Grid 12) := box27686_26_gram1145_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1145_run0_eq : (box27686_26_gram1141_right.bind (run row27686Orientation.signs 21 0x85a1862184a761a582738173a653635287a1527381737653635287a153715273817387a175a1a471a371)) = box27686_26_gram1145_run0 := by decide +kernel

private theorem box27686_26_gram1145_run : box27686_26_gram1141_right.bind (run row27686Orientation.signs 21 0x85a1862184a761a582738173a653635287a1527381737653635287a153715273817387a175a1a471a371) = box27686_26_gram1145_run0 :=
  box27686_26_gram1145_run0_eq

private def box27686_26_gram1145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1145_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram1145_left : Option (Grid 12) := box27686_26_gram1145_leftRows.map Grid.ofRows
private theorem box27686_26_gram1145_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1145_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram1145_left := by decide +kernel

private def box27686_26_gram1145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1145_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram1145_right : Option (Grid 12) := box27686_26_gram1145_rightRows.map Grid.ofRows
private theorem box27686_26_gram1145_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1145_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram1145_right := by decide +kernel

private def box27686_26_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1145_left.bind (run row27686Orientation.signs 32 0x98b69671973186217621984096b861a5a68591748493978385738273a6539843635287a184715371437140318621984043a7827352738173807387a175a184a1a471a371537143717031))).map Grid.toRows)
private def box27686_26_gram1146_run0 : Option (Grid 12) := box27686_26_gram1146_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1146_run0_eq : (box27686_26_gram1145_left.bind (run row27686Orientation.signs 32 0x98b69671973186217621984096b861a5a68591748493978385738273a6539843635287a184715371437140318621984043a7827352738173807387a175a184a1a471a371537143717031)) = box27686_26_gram1146_run0 := by decide +kernel

private def box27686_26_gram1146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1146_run0.bind (run row27686Orientation.signs 5 0x98b69671973186217621))).map Grid.toRows)
private def box27686_26_gram1146_run32 : Option (Grid 12) := box27686_26_gram1146_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1146_run32_eq : (box27686_26_gram1146_run0.bind (run row27686Orientation.signs 5 0x98b69671973186217621)) = box27686_26_gram1146_run32 := by decide +kernel

private theorem box27686_26_gram1146_run : box27686_26_gram1145_left.bind (run row27686Orientation.signs 37 0x98b69671973186217621984096b861a5a68591748493978385738273a6539843635287a184715371437140318621984043a7827352738173807387a175a184a1a471a371537143717031) = box27686_26_gram1146_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b69671973186217621984096b861a5a68591748493978385738273a6539843635287a184715371437140318621984043a7827352738173807387a175a184a1a471a371537143717031 box27686_26_gram1146_run0_eq (box27686_26_gram1146_run32_eq)

def box27686_26_gram1146 : Tree 12 := .close 37 0x98b69671973186217621984096b861a5a68591748493978385738273a6539843635287a184715371437140318621984043a7827352738173807387a175a184a1a471a371537143717031
private theorem box27686_26_gram1146_checked : box27686_26_gram1146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1145_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1146_run (by decide +kernel)

private def box27686_26_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1145_right.bind (run row27686Orientation.signs 32 0x86b996b898b686717621984096402130321096b864a561a5817321738073605287a184a1a68186716471a621762198402130321061a5a68561758573a27352738173217380735073703287a185a184a154715371403176212130321043a761a5a685617585738173217387a175a1a471a3715371437170317621))).map Grid.toRows)
private def box27686_26_gram1147_run0 : Option (Grid 12) := box27686_26_gram1147_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1147_run0_eq : (box27686_26_gram1145_right.bind (run row27686Orientation.signs 32 0x86b996b898b686717621984096402130321096b864a561a5817321738073605287a184a1a68186716471a621762198402130321061a5a68561758573a27352738173217380735073703287a185a184a154715371403176212130321043a761a5a685617585738173217387a175a1a471a3715371437170317621)) = box27686_26_gram1147_run0 := by decide +kernel

private def box27686_26_gram1147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1147_run0.bind (run row27686Orientation.signs 29 0x86b996b898b686717621984096402130321096b864a561a5817321738073605287a184a1a68186716471a621762198402130321061a5a6856175))).map Grid.toRows)
private def box27686_26_gram1147_run32 : Option (Grid 12) := box27686_26_gram1147_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1147_run32_eq : (box27686_26_gram1147_run0.bind (run row27686Orientation.signs 29 0x86b996b898b686717621984096402130321096b864a561a5817321738073605287a184a1a68186716471a621762198402130321061a5a6856175)) = box27686_26_gram1147_run32 := by decide +kernel

private theorem box27686_26_gram1147_run : box27686_26_gram1145_right.bind (run row27686Orientation.signs 61 0x86b996b898b686717621984096402130321096b864a561a5817321738073605287a184a1a68186716471a621762198402130321061a5a68561758573a27352738173217380735073703287a185a184a154715371403176212130321043a761a5a685617585738173217387a175a1a471a3715371437170317621) = box27686_26_gram1147_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x86b996b898b686717621984096402130321096b864a561a5817321738073605287a184a1a68186716471a621762198402130321061a5a68561758573a27352738173217380735073703287a185a184a154715371403176212130321043a761a5a685617585738173217387a175a1a471a3715371437170317621 box27686_26_gram1147_run0_eq (box27686_26_gram1147_run32_eq)

def box27686_26_gram1147 : Tree 12 := .close 61 0x86b996b898b686717621984096402130321096b864a561a5817321738073605287a184a1a68186716471a621762198402130321061a5a68561758573a27352738173217380735073703287a185a184a154715371403176212130321043a761a5a685617585738173217387a175a1a471a3715371437170317621
private theorem box27686_26_gram1147_checked : box27686_26_gram1147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1145_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1147_run (by decide +kernel)

def box27686_26_gram1145 : Tree 12 := .split 21 0x85a1862184a761a582738173a653635287a1527381737653635287a153715273817387a175a1a471a371 1 7 (-38946335238856) box27686_26_gram1146 box27686_26_gram1147
private theorem box27686_26_gram1145_checked : box27686_26_gram1145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1141_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1145_run box27686_26_gram1145_left_eq box27686_26_gram1145_right_eq box27686_26_gram1146_checked box27686_26_gram1147_checked

def box27686_26_gram1141 : Tree 12 := .split 13 0x2130321021732130321021732130321021736372537121303210 1 10 (84273847033508) box27686_26_gram1142 box27686_26_gram1145
private theorem box27686_26_gram1141_checked : box27686_26_gram1141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1135_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1141_run box27686_26_gram1141_left_eq box27686_26_gram1141_right_eq box27686_26_gram1142_checked box27686_26_gram1145_checked

def box27686_26_gram1135 : Tree 12 := .split 10 0x21303210217321303210217332102130321075a1 3 7 (31898843939491) box27686_26_gram1136 box27686_26_gram1141
theorem box27686_26_gram1135_checked : box27686_26_gram1135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1125_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1135_run box27686_26_gram1135_left_eq box27686_26_gram1135_right_eq box27686_26_gram1136_checked box27686_26_gram1141_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
