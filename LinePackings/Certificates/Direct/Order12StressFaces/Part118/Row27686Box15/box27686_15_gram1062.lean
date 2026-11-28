module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1032_right.bind (run row27686Orientation.signs 30 0x7621213032106175762121303210615252732173765363527032537195412130321075a352732173637253712130321075a321735471a37121303210))).map Grid.toRows)
private def box27686_15_gram1062_run0 : Option (Grid 12) := box27686_15_gram1062_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1062_run0_eq : (box27686_15_gram1032_right.bind (run row27686Orientation.signs 30 0x7621213032106175762121303210615252732173765363527032537195412130321075a352732173637253712130321075a321735471a37121303210)) = box27686_15_gram1062_run0 := by decide +kernel

private theorem box27686_15_gram1062_run : box27686_15_gram1032_right.bind (run row27686Orientation.signs 30 0x7621213032106175762121303210615252732173765363527032537195412130321075a352732173637253712130321075a321735471a37121303210) = box27686_15_gram1062_run0 :=
  box27686_15_gram1062_run0_eq

private def box27686_15_gram1062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1062_run0 0 0 1 10 (137278610193285) false).map Grid.toRows)
private def box27686_15_gram1062_left : Option (Grid 12) := box27686_15_gram1062_leftRows.map Grid.ofRows
private theorem box27686_15_gram1062_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1062_run0 0 0 1 10 (137278610193285) false = box27686_15_gram1062_left := by decide +kernel

private def box27686_15_gram1062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1062_run0 0 0 1 10 (137278610193285) true).map Grid.toRows)
private def box27686_15_gram1062_right : Option (Grid 12) := box27686_15_gram1062_rightRows.map Grid.ofRows
private theorem box27686_15_gram1062_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1062_run0 0 0 1 10 (137278610193285) true = box27686_15_gram1062_right := by decide +kernel

private def box27686_15_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1062_left.bind (run row27686Orientation.signs 3 0x87a154a1a471))).map Grid.toRows)
private def box27686_15_gram1063_run0 : Option (Grid 12) := box27686_15_gram1063_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1063_run0_eq : (box27686_15_gram1062_left.bind (run row27686Orientation.signs 3 0x87a154a1a471)) = box27686_15_gram1063_run0 := by decide +kernel

private theorem box27686_15_gram1063_run : box27686_15_gram1062_left.bind (run row27686Orientation.signs 3 0x87a154a1a471) = box27686_15_gram1063_run0 :=
  box27686_15_gram1063_run0_eq

private def box27686_15_gram1063_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1063_run0 0 0 3 7 (27468391284405) false).map Grid.toRows)
private def box27686_15_gram1063_left : Option (Grid 12) := box27686_15_gram1063_leftRows.map Grid.ofRows
private theorem box27686_15_gram1063_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1063_run0 0 0 3 7 (27468391284405) false = box27686_15_gram1063_left := by decide +kernel

private def box27686_15_gram1063_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1063_run0 0 0 3 7 (27468391284405) true).map Grid.toRows)
private def box27686_15_gram1063_right : Option (Grid 12) := box27686_15_gram1063_rightRows.map Grid.ofRows
private theorem box27686_15_gram1063_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1063_run0 0 0 3 7 (27468391284405) true = box27686_15_gram1063_right := by decide +kernel

private def box27686_15_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1063_left.bind (run row27686Orientation.signs 32 0xb764b493b7637632b781b37163212130321063b9b39898b6b176617587a3b78186717621a32196406175b79487a375a36493b193a27321739853954391436072b162643271329671857164715471a371537143719731423140317621a32163216021954091402130321043a7617587a375a3a27321735073914371325471a37153714371703140317621a3212130321043a775a3b783a273217371327032a3715371))).map Grid.toRows)
private def box27686_15_gram1064_run0 : Option (Grid 12) := box27686_15_gram1064_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1064_run0_eq : (box27686_15_gram1063_left.bind (run row27686Orientation.signs 32 0xb764b493b7637632b781b37163212130321063b9b39898b6b176617587a3b78186717621a32196406175b79487a375a36493b193a27321739853954391436072b162643271329671857164715471a371537143719731423140317621a32163216021954091402130321043a7617587a375a3a27321735073914371325471a37153714371703140317621a3212130321043a775a3b783a273217371327032a3715371)) = box27686_15_gram1064_run0 := by decide +kernel

private def box27686_15_gram1064_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1064_run0.bind (run row27686Orientation.signs 32 0xb764b493b7637632b781b37163212130321063b9b39898b6b176617587a3b78186717621a32196406175b79487a375a36493b193a27321739853954391436072b162643271329671857164715471a371537143719731423140317621a32163216021))).map Grid.toRows)
private def box27686_15_gram1064_run32 : Option (Grid 12) := box27686_15_gram1064_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1064_run32_eq : (box27686_15_gram1064_run0.bind (run row27686Orientation.signs 32 0xb764b493b7637632b781b37163212130321063b9b39898b6b176617587a3b78186717621a32196406175b79487a375a36493b193a27321739853954391436072b162643271329671857164715471a371537143719731423140317621a32163216021)) = box27686_15_gram1064_run32 := by decide +kernel

private def box27686_15_gram1064_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1064_run32.bind (run row27686Orientation.signs 17 0xb764b493b7637632b781b37163212130321063b9b39898b6b176617587a3b7818671))).map Grid.toRows)
private def box27686_15_gram1064_run64 : Option (Grid 12) := box27686_15_gram1064_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1064_run64_eq : (box27686_15_gram1064_run32.bind (run row27686Orientation.signs 17 0xb764b493b7637632b781b37163212130321063b9b39898b6b176617587a3b7818671)) = box27686_15_gram1064_run64 := by decide +kernel

private theorem box27686_15_gram1064_run : box27686_15_gram1063_left.bind (run row27686Orientation.signs 81 0xb764b493b7637632b781b37163212130321063b9b39898b6b176617587a3b78186717621a32196406175b79487a375a36493b193a27321739853954391436072b162643271329671857164715471a371537143719731423140317621a32163216021954091402130321043a7617587a375a3a27321735073914371325471a37153714371703140317621a3212130321043a775a3b783a273217371327032a3715371) = box27686_15_gram1064_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0xb764b493b7637632b781b37163212130321063b9b39898b6b176617587a3b78186717621a32196406175b79487a375a36493b193a27321739853954391436072b162643271329671857164715471a371537143719731423140317621a32163216021954091402130321043a7617587a375a3a27321735073914371325471a37153714371703140317621a3212130321043a775a3b783a273217371327032a3715371 box27686_15_gram1064_run0_eq (run_from_eq row27686Orientation.signs 32 17 0xb764b493b7637632b781b37163212130321063b9b39898b6b176617587a3b78186717621a32196406175b79487a375a36493b193a27321739853954391436072b162643271329671857164715471a371537143719731423140317621a32163216021 box27686_15_gram1064_run32_eq (box27686_15_gram1064_run64_eq))

def box27686_15_gram1064 : Tree 12 := .close 81 0xb764b493b7637632b781b37163212130321063b9b39898b6b176617587a3b78186717621a32196406175b79487a375a36493b193a27321739853954391436072b162643271329671857164715471a371537143719731423140317621a32163216021954091402130321043a7617587a375a3a27321735073914371325471a37153714371703140317621a3212130321043a775a3b783a273217371327032a3715371
private theorem box27686_15_gram1064_checked : box27686_15_gram1064.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1063_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1064_run (by decide +kernel)

private def box27686_15_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1063_right.bind (run row27686Orientation.signs 4 0x2130321043a72173))).map Grid.toRows)
private def box27686_15_gram1065_run0 : Option (Grid 12) := box27686_15_gram1065_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1065_run0_eq : (box27686_15_gram1063_right.bind (run row27686Orientation.signs 4 0x2130321043a72173)) = box27686_15_gram1065_run0 := by decide +kernel

private theorem box27686_15_gram1065_run : box27686_15_gram1063_right.bind (run row27686Orientation.signs 4 0x2130321043a72173) = box27686_15_gram1065_run0 :=
  box27686_15_gram1065_run0_eq

private def box27686_15_gram1065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1065_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram1065_left : Option (Grid 12) := box27686_15_gram1065_leftRows.map Grid.ofRows
private theorem box27686_15_gram1065_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1065_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram1065_left := by decide +kernel

private def box27686_15_gram1065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1065_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram1065_right : Option (Grid 12) := box27686_15_gram1065_rightRows.map Grid.ofRows
private theorem box27686_15_gram1065_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1065_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram1065_right := by decide +kernel

private def box27686_15_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1065_left.bind (run row27686Orientation.signs 23 0xb7948573b16296715371973176219540914061a550314031a62187a375a3b193a273507391435471a37153714371))).map Grid.toRows)
private def box27686_15_gram1066_run0 : Option (Grid 12) := box27686_15_gram1066_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1066_run0_eq : (box27686_15_gram1065_left.bind (run row27686Orientation.signs 23 0xb7948573b16296715371973176219540914061a550314031a62187a375a3b193a273507391435471a37153714371)) = box27686_15_gram1066_run0 := by decide +kernel

private theorem box27686_15_gram1066_run : box27686_15_gram1065_left.bind (run row27686Orientation.signs 23 0xb7948573b16296715371973176219540914061a550314031a62187a375a3b193a273507391435471a37153714371) = box27686_15_gram1066_run0 :=
  box27686_15_gram1066_run0_eq

private def box27686_15_gram1066_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1066_run0 0 0 1 10 (125747291568416) false).map Grid.toRows)
private def box27686_15_gram1066_left : Option (Grid 12) := box27686_15_gram1066_leftRows.map Grid.ofRows
private theorem box27686_15_gram1066_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1066_run0 0 0 1 10 (125747291568416) false = box27686_15_gram1066_left := by decide +kernel

private def box27686_15_gram1066_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1066_run0 0 0 1 10 (125747291568416) true).map Grid.toRows)
private def box27686_15_gram1066_right : Option (Grid 12) := box27686_15_gram1066_rightRows.map Grid.ofRows
private theorem box27686_15_gram1066_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1066_run0 0 0 1 10 (125747291568416) true = box27686_15_gram1066_right := by decide +kernel

private def box27686_15_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1066_left.bind (run row27686Orientation.signs 27 0x81b661a5b1939143b1628132b2818261a6218621b39843a798b686a561a582a38573a27382739853954387a175a154a1a471a371a621))).map Grid.toRows)
private def box27686_15_gram1067_run0 : Option (Grid 12) := box27686_15_gram1067_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1067_run0_eq : (box27686_15_gram1066_left.bind (run row27686Orientation.signs 27 0x81b661a5b1939143b1628132b2818261a6218621b39843a798b686a561a582a38573a27382739853954387a175a154a1a471a371a621)) = box27686_15_gram1067_run0 := by decide +kernel

private theorem box27686_15_gram1067_run : box27686_15_gram1066_left.bind (run row27686Orientation.signs 27 0x81b661a5b1939143b1628132b2818261a6218621b39843a798b686a561a582a38573a27382739853954387a175a154a1a471a371a621) = box27686_15_gram1067_run0 :=
  box27686_15_gram1067_run0_eq

def box27686_15_gram1067 : Tree 12 := .close 27 0x81b661a5b1939143b1628132b2818261a6218621b39843a798b686a561a582a38573a27382739853954387a175a154a1a471a371a621
private theorem box27686_15_gram1067_checked : box27686_15_gram1067.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1066_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1067_run (by decide +kernel)

private def box27686_15_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1066_right.bind (run row27686Orientation.signs 22 0x81b6b1766175b193b7837632b7816371762163b9b39898b698539543b16296718671617587a375a154a1a371))).map Grid.toRows)
private def box27686_15_gram1068_run0 : Option (Grid 12) := box27686_15_gram1068_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1068_run0_eq : (box27686_15_gram1066_right.bind (run row27686Orientation.signs 22 0x81b6b1766175b193b7837632b7816371762163b9b39898b698539543b16296718671617587a375a154a1a371)) = box27686_15_gram1068_run0 := by decide +kernel

private theorem box27686_15_gram1068_run : box27686_15_gram1066_right.bind (run row27686Orientation.signs 22 0x81b6b1766175b193b7837632b7816371762163b9b39898b698539543b16296718671617587a375a154a1a371) = box27686_15_gram1068_run0 :=
  box27686_15_gram1068_run0_eq

def box27686_15_gram1068 : Tree 12 := .close 22 0x81b6b1766175b193b7837632b7816371762163b9b39898b698539543b16296718671617587a375a154a1a371
private theorem box27686_15_gram1068_checked : box27686_15_gram1068.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1066_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1068_run (by decide +kernel)

def box27686_15_gram1066 : Tree 12 := .split 23 0xb7948573b16296715371973176219540914061a550314031a62187a375a3b193a273507391435471a37153714371 1 10 (125747291568416) box27686_15_gram1067 box27686_15_gram1068
private theorem box27686_15_gram1066_checked : box27686_15_gram1066.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1065_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1066_run box27686_15_gram1066_left_eq box27686_15_gram1066_right_eq box27686_15_gram1067_checked box27686_15_gram1068_checked

private def box27686_15_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1065_right.bind (run row27686Orientation.signs 32 0xba73ba63b763a653a382b781b371637153718261a321321063b8b39898b6b1766175b79475a3b193b783a2738273985395439143a38287327132867185715471537143718271826197317621a3217321964095409140213032106475617587a375a3a273827321736072b162713264a186716471a37153714031a6217621a3217321602150212130321043a7617575a3a2732173a371537143717621))).map Grid.toRows)
private def box27686_15_gram1069_run0 : Option (Grid 12) := box27686_15_gram1069_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1069_run0_eq : (box27686_15_gram1065_right.bind (run row27686Orientation.signs 32 0xba73ba63b763a653a382b781b371637153718261a321321063b8b39898b6b1766175b79475a3b193b783a2738273985395439143a38287327132867185715471537143718271826197317621a3217321964095409140213032106475617587a375a3a273827321736072b162713264a186716471a37153714031a6217621a3217321602150212130321043a7617575a3a2732173a371537143717621)) = box27686_15_gram1069_run0 := by decide +kernel

private def box27686_15_gram1069_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1069_run0.bind (run row27686Orientation.signs 32 0xba73ba63b763a653a382b781b371637153718261a321321063b8b39898b6b1766175b79475a3b193b783a2738273985395439143a38287327132867185715471537143718271826197317621a3217321964095409140213032106475))).map Grid.toRows)
private def box27686_15_gram1069_run32 : Option (Grid 12) := box27686_15_gram1069_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1069_run32_eq : (box27686_15_gram1069_run0.bind (run row27686Orientation.signs 32 0xba73ba63b763a653a382b781b371637153718261a321321063b8b39898b6b1766175b79475a3b193b783a2738273985395439143a38287327132867185715471537143718271826197317621a3217321964095409140213032106475)) = box27686_15_gram1069_run32 := by decide +kernel

private def box27686_15_gram1069_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1069_run32.bind (run row27686Orientation.signs 14 0xba73ba63b763a653a382b781b371637153718261a321321063b8b398))).map Grid.toRows)
private def box27686_15_gram1069_run64 : Option (Grid 12) := box27686_15_gram1069_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1069_run64_eq : (box27686_15_gram1069_run32.bind (run row27686Orientation.signs 14 0xba73ba63b763a653a382b781b371637153718261a321321063b8b398)) = box27686_15_gram1069_run64 := by decide +kernel

private theorem box27686_15_gram1069_run : box27686_15_gram1065_right.bind (run row27686Orientation.signs 78 0xba73ba63b763a653a382b781b371637153718261a321321063b8b39898b6b1766175b79475a3b193b783a2738273985395439143a38287327132867185715471537143718271826197317621a3217321964095409140213032106475617587a375a3a273827321736072b162713264a186716471a37153714031a6217621a3217321602150212130321043a7617575a3a2732173a371537143717621) = box27686_15_gram1069_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0xba73ba63b763a653a382b781b371637153718261a321321063b8b39898b6b1766175b79475a3b193b783a2738273985395439143a38287327132867185715471537143718271826197317621a3217321964095409140213032106475617587a375a3a273827321736072b162713264a186716471a37153714031a6217621a3217321602150212130321043a7617575a3a2732173a371537143717621 box27686_15_gram1069_run0_eq (run_from_eq row27686Orientation.signs 32 14 0xba73ba63b763a653a382b781b371637153718261a321321063b8b39898b6b1766175b79475a3b193b783a2738273985395439143a38287327132867185715471537143718271826197317621a3217321964095409140213032106475 box27686_15_gram1069_run32_eq (box27686_15_gram1069_run64_eq))

def box27686_15_gram1069 : Tree 12 := .close 78 0xba73ba63b763a653a382b781b371637153718261a321321063b8b39898b6b1766175b79475a3b193b783a2738273985395439143a38287327132867185715471537143718271826197317621a3217321964095409140213032106475617587a375a3a273827321736072b162713264a186716471a37153714031a6217621a3217321602150212130321043a7617575a3a2732173a371537143717621
private theorem box27686_15_gram1069_checked : box27686_15_gram1069.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1065_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1069_run (by decide +kernel)

def box27686_15_gram1065 : Tree 12 := .split 4 0x2130321043a72173 1 7 (-33254500174424) box27686_15_gram1066 box27686_15_gram1069
private theorem box27686_15_gram1065_checked : box27686_15_gram1065.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1063_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1065_run box27686_15_gram1065_left_eq box27686_15_gram1065_right_eq box27686_15_gram1066_checked box27686_15_gram1069_checked

def box27686_15_gram1063 : Tree 12 := .split 3 0x87a154a1a471 3 7 (27468391284405) box27686_15_gram1064 box27686_15_gram1065
private theorem box27686_15_gram1063_checked : box27686_15_gram1063.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1062_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1063_run box27686_15_gram1063_left_eq box27686_15_gram1063_right_eq box27686_15_gram1064_checked box27686_15_gram1065_checked

private def box27686_15_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1062_right.bind (run row27686Orientation.signs 17 0xa940a0515031502175a3527353716451403143a76175a97475a387a154a1a471a371))).map Grid.toRows)
private def box27686_15_gram1070_run0 : Option (Grid 12) := box27686_15_gram1070_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1070_run0_eq : (box27686_15_gram1062_right.bind (run row27686Orientation.signs 17 0xa940a0515031502175a3527353716451403143a76175a97475a387a154a1a471a371)) = box27686_15_gram1070_run0 := by decide +kernel

private theorem box27686_15_gram1070_run : box27686_15_gram1062_right.bind (run row27686Orientation.signs 17 0xa940a0515031502175a3527353716451403143a76175a97475a387a154a1a471a371) = box27686_15_gram1070_run0 :=
  box27686_15_gram1070_run0_eq

private def box27686_15_gram1070_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1070_run0 0 0 3 7 (27468391284405) false).map Grid.toRows)
private def box27686_15_gram1070_left : Option (Grid 12) := box27686_15_gram1070_leftRows.map Grid.ofRows
private theorem box27686_15_gram1070_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1070_run0 0 0 3 7 (27468391284405) false = box27686_15_gram1070_left := by decide +kernel

private def box27686_15_gram1070_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1070_run0 0 0 3 7 (27468391284405) true).map Grid.toRows)
private def box27686_15_gram1070_right : Option (Grid 12) := box27686_15_gram1070_rightRows.map Grid.ofRows
private theorem box27686_15_gram1070_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1070_run0 0 0 3 7 (27468391284405) true = box27686_15_gram1070_right := by decide +kernel

private def box27686_15_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1070_left.bind (run row27686Orientation.signs 32 0x103232612130321063b9b39898b6617596a375a321739853954343727632713286718571a371637153714231a62176216321a940964095402130321043a76475617587a375a390a3a1732173a0736072763271327032a371637153717031))).map Grid.toRows)
private def box27686_15_gram1071_run0 : Option (Grid 12) := box27686_15_gram1071_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1071_run0_eq : (box27686_15_gram1070_left.bind (run row27686Orientation.signs 32 0x103232612130321063b9b39898b6617596a375a321739853954343727632713286718571a371637153714231a62176216321a940964095402130321043a76475617587a375a390a3a1732173a0736072763271327032a371637153717031)) = box27686_15_gram1071_run0 := by decide +kernel

private def box27686_15_gram1071_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1071_run0.bind (run row27686Orientation.signs 15 0x103232612130321063b9b39898b6617596a375a321739853954343727632))).map Grid.toRows)
private def box27686_15_gram1071_run32 : Option (Grid 12) := box27686_15_gram1071_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1071_run32_eq : (box27686_15_gram1071_run0.bind (run row27686Orientation.signs 15 0x103232612130321063b9b39898b6617596a375a321739853954343727632)) = box27686_15_gram1071_run32 := by decide +kernel

private theorem box27686_15_gram1071_run : box27686_15_gram1070_left.bind (run row27686Orientation.signs 47 0x103232612130321063b9b39898b6617596a375a321739853954343727632713286718571a371637153714231a62176216321a940964095402130321043a76475617587a375a390a3a1732173a0736072763271327032a371637153717031) = box27686_15_gram1071_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x103232612130321063b9b39898b6617596a375a321739853954343727632713286718571a371637153714231a62176216321a940964095402130321043a76475617587a375a390a3a1732173a0736072763271327032a371637153717031 box27686_15_gram1071_run0_eq (box27686_15_gram1071_run32_eq)

def box27686_15_gram1071 : Tree 12 := .close 47 0x103232612130321063b9b39898b6617596a375a321739853954343727632713286718571a371637153714231a62176216321a940964095402130321043a76475617587a375a390a3a1732173a0736072763271327032a371637153717031
private theorem box27686_15_gram1071_checked : box27686_15_gram1071.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1070_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1071_run (by decide +kernel)

private def box27686_15_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1070_right.bind (run row27686Orientation.signs 32 0x81b6b193b371b176b781b794b193b39898b6964064909640647590a39853b16276326471a05197318621762163216021a94095409140213032106375617575a3827321735073914382a185715371a051403176212130321043a787a375a3b78321735073a072a3717031))).map Grid.toRows)
private def box27686_15_gram1072_run0 : Option (Grid 12) := box27686_15_gram1072_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1072_run0_eq : (box27686_15_gram1070_right.bind (run row27686Orientation.signs 32 0x81b6b193b371b176b781b794b193b39898b6964064909640647590a39853b16276326471a05197318621762163216021a94095409140213032106375617575a3827321735073914382a185715371a051403176212130321043a787a375a3b78321735073a072a3717031)) = box27686_15_gram1072_run0 := by decide +kernel

private def box27686_15_gram1072_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1072_run0.bind (run row27686Orientation.signs 21 0x81b6b193b371b176b781b794b193b39898b6964064909640647590a39853b16276326471a05197318621))).map Grid.toRows)
private def box27686_15_gram1072_run32 : Option (Grid 12) := box27686_15_gram1072_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1072_run32_eq : (box27686_15_gram1072_run0.bind (run row27686Orientation.signs 21 0x81b6b193b371b176b781b794b193b39898b6964064909640647590a39853b16276326471a05197318621)) = box27686_15_gram1072_run32 := by decide +kernel

private theorem box27686_15_gram1072_run : box27686_15_gram1070_right.bind (run row27686Orientation.signs 53 0x81b6b193b371b176b781b794b193b39898b6964064909640647590a39853b16276326471a05197318621762163216021a94095409140213032106375617575a3827321735073914382a185715371a051403176212130321043a787a375a3b78321735073a072a3717031) = box27686_15_gram1072_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x81b6b193b371b176b781b794b193b39898b6964064909640647590a39853b16276326471a05197318621762163216021a94095409140213032106375617575a3827321735073914382a185715371a051403176212130321043a787a375a3b78321735073a072a3717031 box27686_15_gram1072_run0_eq (box27686_15_gram1072_run32_eq)

def box27686_15_gram1072 : Tree 12 := .close 53 0x81b6b193b371b176b781b794b193b39898b6964064909640647590a39853b16276326471a05197318621762163216021a94095409140213032106375617575a3827321735073914382a185715371a051403176212130321043a787a375a3b78321735073a072a3717031
private theorem box27686_15_gram1072_checked : box27686_15_gram1072.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1070_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1072_run (by decide +kernel)

def box27686_15_gram1070 : Tree 12 := .split 17 0xa940a0515031502175a3527353716451403143a76175a97475a387a154a1a471a371 3 7 (27468391284405) box27686_15_gram1071 box27686_15_gram1072
private theorem box27686_15_gram1070_checked : box27686_15_gram1070.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1062_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1070_run box27686_15_gram1070_left_eq box27686_15_gram1070_right_eq box27686_15_gram1071_checked box27686_15_gram1072_checked

def box27686_15_gram1062 : Tree 12 := .split 30 0x7621213032106175762121303210615252732173765363527032537195412130321075a352732173637253712130321075a321735471a37121303210 1 10 (137278610193285) box27686_15_gram1063 box27686_15_gram1070
theorem box27686_15_gram1062_checked : box27686_15_gram1062.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1032_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1062_run box27686_15_gram1062_left_eq box27686_15_gram1062_right_eq box27686_15_gram1063_checked box27686_15_gram1070_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
