module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram241_right.bind (run row27686Orientation.signs 32 0x52735371954173212130321075a3217343725471a3715371423173212130321075a3437271325371423173212130321043a775a32173a371537173212130321075a321737132213032102173213032102173213032102173a4713270a3717031))).map Grid.toRows)
private def box27686_8_gram335_run0 : Option (Grid 12) := box27686_8_gram335_run0Rows.map Grid.ofRows
private theorem box27686_8_gram335_run0_eq : (box27686_8_gram241_right.bind (run row27686Orientation.signs 32 0x52735371954173212130321075a3217343725471a3715371423173212130321075a3437271325371423173212130321043a775a32173a371537173212130321075a321737132213032102173213032102173213032102173a4713270a3717031)) = box27686_8_gram335_run0 := by decide +kernel

private def box27686_8_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram335_run0.bind (run row27686Orientation.signs 16 0x52735371954173212130321075a3217343725471a37153714231732121303210))).map Grid.toRows)
private def box27686_8_gram335_run32 : Option (Grid 12) := box27686_8_gram335_run32Rows.map Grid.ofRows
private theorem box27686_8_gram335_run32_eq : (box27686_8_gram335_run0.bind (run row27686Orientation.signs 16 0x52735371954173212130321075a3217343725471a37153714231732121303210)) = box27686_8_gram335_run32 := by decide +kernel

private theorem box27686_8_gram335_run : box27686_8_gram241_right.bind (run row27686Orientation.signs 48 0x52735371954173212130321075a3217343725471a3715371423173212130321075a3437271325371423173212130321043a775a32173a371537173212130321075a321737132213032102173213032102173213032102173a4713270a3717031) = box27686_8_gram335_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x52735371954173212130321075a3217343725471a3715371423173212130321075a3437271325371423173212130321043a775a32173a371537173212130321075a321737132213032102173213032102173213032102173a4713270a3717031 box27686_8_gram335_run0_eq (box27686_8_gram335_run32_eq)

private def box27686_8_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram335_run32 0 0 1 10 (142549344359854) false).map Grid.toRows)
private def box27686_8_gram335_left : Option (Grid 12) := box27686_8_gram335_leftRows.map Grid.ofRows
private theorem box27686_8_gram335_left_eq : splitChild? row27686Orientation.signs box27686_8_gram335_run32 0 0 1 10 (142549344359854) false = box27686_8_gram335_left := by decide +kernel

private def box27686_8_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram335_run32 0 0 1 10 (142549344359854) true).map Grid.toRows)
private def box27686_8_gram335_right : Option (Grid 12) := box27686_8_gram335_rightRows.map Grid.ofRows
private theorem box27686_8_gram335_right_eq : splitChild? row27686Orientation.signs box27686_8_gram335_run32 0 0 1 10 (142549344359854) true = box27686_8_gram335_right := by decide +kernel

private def box27686_8_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram335_left.bind (run row27686Orientation.signs 28 0x61a5a62161a5a62161a5a62161a5a62161a5a62121303210a27321737321213032102173a37173212130321021736152713287a121303210))).map Grid.toRows)
private def box27686_8_gram336_run0 : Option (Grid 12) := box27686_8_gram336_run0Rows.map Grid.ofRows
private theorem box27686_8_gram336_run0_eq : (box27686_8_gram335_left.bind (run row27686Orientation.signs 28 0x61a5a62161a5a62161a5a62161a5a62161a5a62121303210a27321737321213032102173a37173212130321021736152713287a121303210)) = box27686_8_gram336_run0 := by decide +kernel

private theorem box27686_8_gram336_run : box27686_8_gram335_left.bind (run row27686Orientation.signs 28 0x61a5a62161a5a62161a5a62161a5a62161a5a62121303210a27321737321213032102173a37173212130321021736152713287a121303210) = box27686_8_gram336_run0 :=
  box27686_8_gram336_run0_eq

private def box27686_8_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram336_run0 0 0 3 7 (-3680862290497) false).map Grid.toRows)
private def box27686_8_gram336_left : Option (Grid 12) := box27686_8_gram336_leftRows.map Grid.ofRows
private theorem box27686_8_gram336_left_eq : splitChild? row27686Orientation.signs box27686_8_gram336_run0 0 0 3 7 (-3680862290497) false = box27686_8_gram336_left := by decide +kernel

private def box27686_8_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram336_run0 0 0 3 7 (-3680862290497) true).map Grid.toRows)
private def box27686_8_gram336_right : Option (Grid 12) := box27686_8_gram336_rightRows.map Grid.ofRows
private theorem box27686_8_gram336_right_eq : splitChild? row27686Orientation.signs box27686_8_gram336_run0 0 0 3 7 (-3680862290497) true = box27686_8_gram336_right := by decide +kernel

private def box27686_8_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram336_left.bind (run row27686Orientation.signs 32 0x9064605464936471547143714031762163216021502196103210617575a352732173914364726372607276327132a37153714371427176217321632170212130321075a3217363727132))).map Grid.toRows)
private def box27686_8_gram337_run0 : Option (Grid 12) := box27686_8_gram337_run0Rows.map Grid.ofRows
private theorem box27686_8_gram337_run0_eq : (box27686_8_gram336_left.bind (run row27686Orientation.signs 32 0x9064605464936471547143714031762163216021502196103210617575a352732173914364726372607276327132a37153714371427176217321632170212130321075a3217363727132)) = box27686_8_gram337_run0 := by decide +kernel

private def box27686_8_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram337_run0.bind (run row27686Orientation.signs 5 0x90646054649364715471))).map Grid.toRows)
private def box27686_8_gram337_run32 : Option (Grid 12) := box27686_8_gram337_run32Rows.map Grid.ofRows
private theorem box27686_8_gram337_run32_eq : (box27686_8_gram337_run0.bind (run row27686Orientation.signs 5 0x90646054649364715471)) = box27686_8_gram337_run32 := by decide +kernel

private theorem box27686_8_gram337_run : box27686_8_gram336_left.bind (run row27686Orientation.signs 37 0x9064605464936471547143714031762163216021502196103210617575a352732173914364726372607276327132a37153714371427176217321632170212130321075a3217363727132) = box27686_8_gram337_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x9064605464936471547143714031762163216021502196103210617575a352732173914364726372607276327132a37153714371427176217321632170212130321075a3217363727132 box27686_8_gram337_run0_eq (box27686_8_gram337_run32_eq)

def box27686_8_gram337 : Tree 12 := .close 37 0x9064605464936471547143714031762163216021502196103210617575a352732173914364726372607276327132a37153714371427176217321632170212130321075a3217363727132
private theorem box27686_8_gram337_checked : box27686_8_gram337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram336_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram337_run (by decide +kernel)

private def box27686_8_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram336_right.bind (run row27686Orientation.signs 32 0x61a53210b193a2739143637260727132a371437150314031a62176212130321061a5a27382732173713253714371a6212130321087a375a321737132a37121303210a2732173))).map Grid.toRows)
private def box27686_8_gram338_run0 : Option (Grid 12) := box27686_8_gram338_run0Rows.map Grid.ofRows
private theorem box27686_8_gram338_run0_eq : (box27686_8_gram336_right.bind (run row27686Orientation.signs 32 0x61a53210b193a2739143637260727132a371437150314031a62176212130321061a5a27382732173713253714371a6212130321087a375a321737132a37121303210a2732173)) = box27686_8_gram338_run0 := by decide +kernel

private def box27686_8_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram338_run0.bind (run row27686Orientation.signs 3 0x61a53210b193))).map Grid.toRows)
private def box27686_8_gram338_run32 : Option (Grid 12) := box27686_8_gram338_run32Rows.map Grid.ofRows
private theorem box27686_8_gram338_run32_eq : (box27686_8_gram338_run0.bind (run row27686Orientation.signs 3 0x61a53210b193)) = box27686_8_gram338_run32 := by decide +kernel

private theorem box27686_8_gram338_run : box27686_8_gram336_right.bind (run row27686Orientation.signs 35 0x61a53210b193a2739143637260727132a371437150314031a62176212130321061a5a27382732173713253714371a6212130321087a375a321737132a37121303210a2732173) = box27686_8_gram338_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x61a53210b193a2739143637260727132a371437150314031a62176212130321061a5a27382732173713253714371a6212130321087a375a321737132a37121303210a2732173 box27686_8_gram338_run0_eq (box27686_8_gram338_run32_eq)

private def box27686_8_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram338_run32 0 0 1 10 (127113493341832) false).map Grid.toRows)
private def box27686_8_gram338_left : Option (Grid 12) := box27686_8_gram338_leftRows.map Grid.ofRows
private theorem box27686_8_gram338_left_eq : splitChild? row27686Orientation.signs box27686_8_gram338_run32 0 0 1 10 (127113493341832) false = box27686_8_gram338_left := by decide +kernel

private def box27686_8_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram338_run32 0 0 1 10 (127113493341832) true).map Grid.toRows)
private def box27686_8_gram338_right : Option (Grid 12) := box27686_8_gram338_rightRows.map Grid.ofRows
private theorem box27686_8_gram338_right_eq : splitChild? row27686Orientation.signs box27686_8_gram338_run32 0 0 1 10 (127113493341832) true = box27686_8_gram338_right := by decide +kernel

private def box27686_8_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram338_left.bind (run row27686Orientation.signs 32 0x81b661a5b193b162b281a62186219160b39898b682a3a2739853a382b16282618621a32160219540961061a58573827387a175a154a1a4718261a62186216021))).map Grid.toRows)
private def box27686_8_gram339_run0 : Option (Grid 12) := box27686_8_gram339_run0Rows.map Grid.ofRows
private theorem box27686_8_gram339_run0_eq : (box27686_8_gram338_left.bind (run row27686Orientation.signs 32 0x81b661a5b193b162b281a62186219160b39898b682a3a2739853a382b16282618621a32160219540961061a58573827387a175a154a1a4718261a62186216021)) = box27686_8_gram339_run0 := by decide +kernel

private theorem box27686_8_gram339_run : box27686_8_gram338_left.bind (run row27686Orientation.signs 32 0x81b661a5b193b162b281a62186219160b39898b682a3a2739853a382b16282618621a32160219540961061a58573827387a175a154a1a4718261a62186216021) = box27686_8_gram339_run0 :=
  box27686_8_gram339_run0_eq

def box27686_8_gram339 : Tree 12 := .close 32 0x81b661a5b193b162b281a62186219160b39898b682a3a2739853a382b16282618621a32160219540961061a58573827387a175a154a1a4718261a62186216021
private theorem box27686_8_gram339_checked : box27686_8_gram339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram338_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram339_run (by decide +kernel)

private def box27686_8_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram338_right.bind (run row27686Orientation.signs 32 0x32656394649352736471961063b9b39898b6985376328621632160219540961061a5857382736072763264a15471537182616451a621862163216021502161a587a3a273527387a175a1a471a371a621))).map Grid.toRows)
private def box27686_8_gram340_run0 : Option (Grid 12) := box27686_8_gram340_run0Rows.map Grid.ofRows
private theorem box27686_8_gram340_run0_eq : (box27686_8_gram338_right.bind (run row27686Orientation.signs 32 0x32656394649352736471961063b9b39898b6985376328621632160219540961061a5857382736072763264a15471537182616451a621862163216021502161a587a3a273527387a175a1a471a371a621)) = box27686_8_gram340_run0 := by decide +kernel

private def box27686_8_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram340_run0.bind (run row27686Orientation.signs 8 0x32656394649352736471961063b9b398))).map Grid.toRows)
private def box27686_8_gram340_run32 : Option (Grid 12) := box27686_8_gram340_run32Rows.map Grid.ofRows
private theorem box27686_8_gram340_run32_eq : (box27686_8_gram340_run0.bind (run row27686Orientation.signs 8 0x32656394649352736471961063b9b398)) = box27686_8_gram340_run32 := by decide +kernel

private theorem box27686_8_gram340_run : box27686_8_gram338_right.bind (run row27686Orientation.signs 40 0x32656394649352736471961063b9b39898b6985376328621632160219540961061a5857382736072763264a15471537182616451a621862163216021502161a587a3a273527387a175a1a471a371a621) = box27686_8_gram340_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x32656394649352736471961063b9b39898b6985376328621632160219540961061a5857382736072763264a15471537182616451a621862163216021502161a587a3a273527387a175a1a471a371a621 box27686_8_gram340_run0_eq (box27686_8_gram340_run32_eq)

def box27686_8_gram340 : Tree 12 := .close 40 0x32656394649352736471961063b9b39898b6985376328621632160219540961061a5857382736072763264a15471537182616451a621862163216021502161a587a3a273527387a175a1a471a371a621
private theorem box27686_8_gram340_checked : box27686_8_gram340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram338_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram340_run (by decide +kernel)

def box27686_8_gram338 : Tree 12 := .split 35 0x61a53210b193a2739143637260727132a371437150314031a62176212130321061a5a27382732173713253714371a6212130321087a375a321737132a37121303210a2732173 1 10 (127113493341832) box27686_8_gram339 box27686_8_gram340
private theorem box27686_8_gram338_checked : box27686_8_gram338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram336_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram338_run box27686_8_gram338_left_eq box27686_8_gram338_right_eq box27686_8_gram339_checked box27686_8_gram340_checked

def box27686_8_gram336 : Tree 12 := .split 28 0x61a5a62161a5a62161a5a62161a5a62161a5a62121303210a27321737321213032102173a37173212130321021736152713287a121303210 3 7 (-3680862290497) box27686_8_gram337 box27686_8_gram338
private theorem box27686_8_gram336_checked : box27686_8_gram336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram335_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram336_run box27686_8_gram336_left_eq box27686_8_gram336_right_eq box27686_8_gram337_checked box27686_8_gram338_checked

private def box27686_8_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram335_right.bind (run row27686Orientation.signs 22 0x3210637587a3a4715371423176212130321061a52173a65376a2635275a352a3a2736372a1327132a3714371))).map Grid.toRows)
private def box27686_8_gram341_run0 : Option (Grid 12) := box27686_8_gram341_run0Rows.map Grid.ofRows
private theorem box27686_8_gram341_run0_eq : (box27686_8_gram335_right.bind (run row27686Orientation.signs 22 0x3210637587a3a4715371423176212130321061a52173a65376a2635275a352a3a2736372a1327132a3714371)) = box27686_8_gram341_run0 := by decide +kernel

private theorem box27686_8_gram341_run : box27686_8_gram335_right.bind (run row27686Orientation.signs 22 0x3210637587a3a4715371423176212130321061a52173a65376a2635275a352a3a2736372a1327132a3714371) = box27686_8_gram341_run0 :=
  box27686_8_gram341_run0_eq

private def box27686_8_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram341_run0 0 0 3 7 (-3680862290497) false).map Grid.toRows)
private def box27686_8_gram341_left : Option (Grid 12) := box27686_8_gram341_leftRows.map Grid.ofRows
private theorem box27686_8_gram341_left_eq : splitChild? row27686Orientation.signs box27686_8_gram341_run0 0 0 3 7 (-3680862290497) false = box27686_8_gram341_left := by decide +kernel

private def box27686_8_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram341_run0 0 0 3 7 (-3680862290497) true).map Grid.toRows)
private def box27686_8_gram341_right : Option (Grid 12) := box27686_8_gram341_rightRows.map Grid.ofRows
private theorem box27686_8_gram341_right_eq : splitChild? row27686Orientation.signs box27686_8_gram341_run0 0 0 3 7 (-3680862290497) true = box27686_8_gram341_right := by decide +kernel

private def box27686_8_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram341_left.bind (run row27686Orientation.signs 24 0x765464936372763264715471437176212130961032106375617575a3217391436472607276327132a371537143717031))).map Grid.toRows)
private def box27686_8_gram342_run0 : Option (Grid 12) := box27686_8_gram342_run0Rows.map Grid.ofRows
private theorem box27686_8_gram342_run0_eq : (box27686_8_gram341_left.bind (run row27686Orientation.signs 24 0x765464936372763264715471437176212130961032106375617575a3217391436472607276327132a371537143717031)) = box27686_8_gram342_run0 := by decide +kernel

private theorem box27686_8_gram342_run : box27686_8_gram341_left.bind (run row27686Orientation.signs 24 0x765464936372763264715471437176212130961032106375617575a3217391436472607276327132a371537143717031) = box27686_8_gram342_run0 :=
  box27686_8_gram342_run0_eq

def box27686_8_gram342 : Tree 12 := .close 24 0x765464936372763264715471437176212130961032106375617575a3217391436472607276327132a371537143717031
private theorem box27686_8_gram342_checked : box27686_8_gram342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram341_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram342_run (by decide +kernel)

private def box27686_8_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram341_right.bind (run row27686Orientation.signs 32 0x326563946493527364714371762121309610321063b9b39843a798b661a5637575a39853914360727632a1327132a471a37153714371a621862176216021954021309610321043a761a56475637575a38573a273827321739143647260727632a1327132703287a1a4715471a3715371437182614031a62186217621602150212130321043a76375617587a375a3a27382735273a17321737132a371))).map Grid.toRows)
private def box27686_8_gram343_run0 : Option (Grid 12) := box27686_8_gram343_run0Rows.map Grid.ofRows
private theorem box27686_8_gram343_run0_eq : (box27686_8_gram341_right.bind (run row27686Orientation.signs 32 0x326563946493527364714371762121309610321063b9b39843a798b661a5637575a39853914360727632a1327132a471a37153714371a621862176216021954021309610321043a761a56475637575a38573a273827321739143647260727632a1327132703287a1a4715471a3715371437182614031a62186217621602150212130321043a76375617587a375a3a27382735273a17321737132a371)) = box27686_8_gram343_run0 := by decide +kernel

private def box27686_8_gram343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram343_run0.bind (run row27686Orientation.signs 32 0x326563946493527364714371762121309610321063b9b39843a798b661a5637575a39853914360727632a1327132a471a37153714371a621862176216021954021309610321043a761a56475637575a38573a2738273217391436472))).map Grid.toRows)
private def box27686_8_gram343_run32 : Option (Grid 12) := box27686_8_gram343_run32Rows.map Grid.ofRows
private theorem box27686_8_gram343_run32_eq : (box27686_8_gram343_run0.bind (run row27686Orientation.signs 32 0x326563946493527364714371762121309610321063b9b39843a798b661a5637575a39853914360727632a1327132a471a37153714371a621862176216021954021309610321043a761a56475637575a38573a2738273217391436472)) = box27686_8_gram343_run32 := by decide +kernel

private def box27686_8_gram343_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram343_run32.bind (run row27686Orientation.signs 14 0x326563946493527364714371762121309610321063b9b39843a798b6))).map Grid.toRows)
private def box27686_8_gram343_run64 : Option (Grid 12) := box27686_8_gram343_run64Rows.map Grid.ofRows
private theorem box27686_8_gram343_run64_eq : (box27686_8_gram343_run32.bind (run row27686Orientation.signs 14 0x326563946493527364714371762121309610321063b9b39843a798b6)) = box27686_8_gram343_run64 := by decide +kernel

private theorem box27686_8_gram343_run : box27686_8_gram341_right.bind (run row27686Orientation.signs 78 0x326563946493527364714371762121309610321063b9b39843a798b661a5637575a39853914360727632a1327132a471a37153714371a621862176216021954021309610321043a761a56475637575a38573a273827321739143647260727632a1327132703287a1a4715471a3715371437182614031a62186217621602150212130321043a76375617587a375a3a27382735273a17321737132a371) = box27686_8_gram343_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x326563946493527364714371762121309610321063b9b39843a798b661a5637575a39853914360727632a1327132a471a37153714371a621862176216021954021309610321043a761a56475637575a38573a273827321739143647260727632a1327132703287a1a4715471a3715371437182614031a62186217621602150212130321043a76375617587a375a3a27382735273a17321737132a371 box27686_8_gram343_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x326563946493527364714371762121309610321063b9b39843a798b661a5637575a39853914360727632a1327132a471a37153714371a621862176216021954021309610321043a761a56475637575a38573a2738273217391436472 box27686_8_gram343_run32_eq (box27686_8_gram343_run64_eq))

def box27686_8_gram343 : Tree 12 := .close 78 0x326563946493527364714371762121309610321063b9b39843a798b661a5637575a39853914360727632a1327132a471a37153714371a621862176216021954021309610321043a761a56475637575a38573a273827321739143647260727632a1327132703287a1a4715471a3715371437182614031a62186217621602150212130321043a76375617587a375a3a27382735273a17321737132a371
private theorem box27686_8_gram343_checked : box27686_8_gram343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram341_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram343_run (by decide +kernel)

def box27686_8_gram341 : Tree 12 := .split 22 0x3210637587a3a4715371423176212130321061a52173a65376a2635275a352a3a2736372a1327132a3714371 3 7 (-3680862290497) box27686_8_gram342 box27686_8_gram343
private theorem box27686_8_gram341_checked : box27686_8_gram341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram335_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram341_run box27686_8_gram341_left_eq box27686_8_gram341_right_eq box27686_8_gram342_checked box27686_8_gram343_checked

def box27686_8_gram335 : Tree 12 := .split 48 0x52735371954173212130321075a3217343725471a3715371423173212130321075a3437271325371423173212130321043a775a32173a371537173212130321075a321737132213032102173213032102173213032102173a4713270a3717031 1 10 (142549344359854) box27686_8_gram336 box27686_8_gram341
theorem box27686_8_gram335_checked : box27686_8_gram335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram241_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram335_run box27686_8_gram335_left_eq box27686_8_gram335_right_eq box27686_8_gram336_checked box27686_8_gram341_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
