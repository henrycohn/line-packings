module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram235_right.bind (run row27686Orientation.signs 32 0x954121737653637243725471537142317321213032102130321043a775a3a17321737132a371537173212130321075a3217371327321632121303210217321303210a9742173a4713270a37197317031))).map Grid.toRows)
private def box27686_7_gram335_run0 : Option (Grid 12) := box27686_7_gram335_run0Rows.map Grid.ofRows
private theorem box27686_7_gram335_run0_eq : (box27686_7_gram235_right.bind (run row27686Orientation.signs 32 0x954121737653637243725471537142317321213032102130321043a775a3a17321737132a371537173212130321075a3217371327321632121303210217321303210a9742173a4713270a37197317031)) = box27686_7_gram335_run0 := by decide +kernel

private def box27686_7_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram335_run0.bind (run row27686Orientation.signs 8 0x95412173765363724372547153714231))).map Grid.toRows)
private def box27686_7_gram335_run32 : Option (Grid 12) := box27686_7_gram335_run32Rows.map Grid.ofRows
private theorem box27686_7_gram335_run32_eq : (box27686_7_gram335_run0.bind (run row27686Orientation.signs 8 0x95412173765363724372547153714231)) = box27686_7_gram335_run32 := by decide +kernel

private theorem box27686_7_gram335_run : box27686_7_gram235_right.bind (run row27686Orientation.signs 40 0x954121737653637243725471537142317321213032102130321043a775a3a17321737132a371537173212130321075a3217371327321632121303210217321303210a9742173a4713270a37197317031) = box27686_7_gram335_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x954121737653637243725471537142317321213032102130321043a775a3a17321737132a371537173212130321075a3217371327321632121303210217321303210a9742173a4713270a37197317031 box27686_7_gram335_run0_eq (box27686_7_gram335_run32_eq)

private def box27686_7_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram335_run32 0 0 1 10 (141875789378470) false).map Grid.toRows)
private def box27686_7_gram335_left : Option (Grid 12) := box27686_7_gram335_leftRows.map Grid.ofRows
private theorem box27686_7_gram335_left_eq : splitChild? row27686Orientation.signs box27686_7_gram335_run32 0 0 1 10 (141875789378470) false = box27686_7_gram335_left := by decide +kernel

private def box27686_7_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram335_run32 0 0 1 10 (141875789378470) true).map Grid.toRows)
private def box27686_7_gram335_right : Option (Grid 12) := box27686_7_gram335_rightRows.map Grid.ofRows
private theorem box27686_7_gram335_right_eq : splitChild? row27686Orientation.signs box27686_7_gram335_run32 0 0 1 10 (141875789378470) true = box27686_7_gram335_right := by decide +kernel

private def box27686_7_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram335_left.bind (run row27686Orientation.signs 32 0x4031762161a59143713243714231a62173212130321061a587a3a27321737132a3714371a62173212130321061a521737132a62173212130321061a5a6212130321061a5a2732173a3717321213032102173732121303210))).map Grid.toRows)
private def box27686_7_gram336_run0 : Option (Grid 12) := box27686_7_gram336_run0Rows.map Grid.ofRows
private theorem box27686_7_gram336_run0_eq : (box27686_7_gram335_left.bind (run row27686Orientation.signs 32 0x4031762161a59143713243714231a62173212130321061a587a3a27321737132a3714371a62173212130321061a521737132a62173212130321061a5a6212130321061a5a2732173a3717321213032102173732121303210)) = box27686_7_gram336_run0 := by decide +kernel

private def box27686_7_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram336_run0.bind (run row27686Orientation.signs 12 0x4031762161a59143713243714231a62173212130321061a5))).map Grid.toRows)
private def box27686_7_gram336_run32 : Option (Grid 12) := box27686_7_gram336_run32Rows.map Grid.ofRows
private theorem box27686_7_gram336_run32_eq : (box27686_7_gram336_run0.bind (run row27686Orientation.signs 12 0x4031762161a59143713243714231a62173212130321061a5)) = box27686_7_gram336_run32 := by decide +kernel

private theorem box27686_7_gram336_run : box27686_7_gram335_left.bind (run row27686Orientation.signs 44 0x4031762161a59143713243714231a62173212130321061a587a3a27321737132a3714371a62173212130321061a521737132a62173212130321061a5a6212130321061a5a2732173a3717321213032102173732121303210) = box27686_7_gram336_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x4031762161a59143713243714231a62173212130321061a587a3a27321737132a3714371a62173212130321061a521737132a62173212130321061a5a6212130321061a5a2732173a3717321213032102173732121303210 box27686_7_gram336_run0_eq (box27686_7_gram336_run32_eq)

private def box27686_7_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram336_run32 0 0 1 10 (126595891405786) false).map Grid.toRows)
private def box27686_7_gram336_left : Option (Grid 12) := box27686_7_gram336_leftRows.map Grid.ofRows
private theorem box27686_7_gram336_left_eq : splitChild? row27686Orientation.signs box27686_7_gram336_run32 0 0 1 10 (126595891405786) false = box27686_7_gram336_left := by decide +kernel

private def box27686_7_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram336_run32 0 0 1 10 (126595891405786) true).map Grid.toRows)
private def box27686_7_gram336_right : Option (Grid 12) := box27686_7_gram336_rightRows.map Grid.ofRows
private theorem box27686_7_gram336_right_eq : splitChild? row27686Orientation.signs box27686_7_gram336_run32 0 0 1 10 (126595891405786) true = box27686_7_gram336_right := by decide +kernel

private def box27686_7_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram336_left.bind (run row27686Orientation.signs 25 0x84939853954054715031502198b675a352735371961075a3607284328571537182618621602161a5827387a175a1a621a321))).map Grid.toRows)
private def box27686_7_gram337_run0 : Option (Grid 12) := box27686_7_gram337_run0Rows.map Grid.ofRows
private theorem box27686_7_gram337_run0_eq : (box27686_7_gram336_left.bind (run row27686Orientation.signs 25 0x84939853954054715031502198b675a352735371961075a3607284328571537182618621602161a5827387a175a1a621a321)) = box27686_7_gram337_run0 := by decide +kernel

private theorem box27686_7_gram337_run : box27686_7_gram336_left.bind (run row27686Orientation.signs 25 0x84939853954054715031502198b675a352735371961075a3607284328571537182618621602161a5827387a175a1a621a321) = box27686_7_gram337_run0 :=
  box27686_7_gram337_run0_eq

private def box27686_7_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram337_run0 0 0 3 7 (-2720120787545) false).map Grid.toRows)
private def box27686_7_gram337_left : Option (Grid 12) := box27686_7_gram337_leftRows.map Grid.ofRows
private theorem box27686_7_gram337_left_eq : splitChild? row27686Orientation.signs box27686_7_gram337_run0 0 0 3 7 (-2720120787545) false = box27686_7_gram337_left := by decide +kernel

private def box27686_7_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram337_run0 0 0 3 7 (-2720120787545) true).map Grid.toRows)
private def box27686_7_gram337_right : Option (Grid 12) := box27686_7_gram337_rightRows.map Grid.ofRows
private theorem box27686_7_gram337_right_eq : splitChild? row27686Orientation.signs box27686_7_gram337_run0 0 0 3 7 (-2720120787545) true = box27686_7_gram337_right := by decide +kernel

private def box27686_7_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram337_left.bind (run row27686Orientation.signs 19 0x6394649364714371762163212130961032102173914364726072763271327032637143717031))).map Grid.toRows)
private def box27686_7_gram338_run0 : Option (Grid 12) := box27686_7_gram338_run0Rows.map Grid.ofRows
private theorem box27686_7_gram338_run0_eq : (box27686_7_gram337_left.bind (run row27686Orientation.signs 19 0x6394649364714371762163212130961032102173914364726072763271327032637143717031)) = box27686_7_gram338_run0 := by decide +kernel

private theorem box27686_7_gram338_run : box27686_7_gram337_left.bind (run row27686Orientation.signs 19 0x6394649364714371762163212130961032102173914364726072763271327032637143717031) = box27686_7_gram338_run0 :=
  box27686_7_gram338_run0_eq

def box27686_7_gram338 : Tree 12 := .close 19 0x6394649364714371762163212130961032102173914364726072763271327032637143717031
private theorem box27686_7_gram338_checked : box27686_7_gram338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram337_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram338_run (by decide +kernel)

private def box27686_7_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram337_right.bind (run row27686Orientation.signs 32 0x81b686a561a585a3b19385739143a382b162b2818571537143718261a621a32191602130321096b8b39898b661a587a375a382a3b193a27381732173a3826072b1628732713287a175a18261a62186217621a3216021984021303210a27382732173807387327132a3717031))).map Grid.toRows)
private def box27686_7_gram339_run0 : Option (Grid 12) := box27686_7_gram339_run0Rows.map Grid.ofRows
private theorem box27686_7_gram339_run0_eq : (box27686_7_gram337_right.bind (run row27686Orientation.signs 32 0x81b686a561a585a3b19385739143a382b162b2818571537143718261a621a32191602130321096b8b39898b661a587a375a382a3b193a27381732173a3826072b1628732713287a175a18261a62186217621a3216021984021303210a27382732173807387327132a3717031)) = box27686_7_gram339_run0 := by decide +kernel

private def box27686_7_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram339_run0.bind (run row27686Orientation.signs 22 0x81b686a561a585a3b19385739143a382b162b2818571537143718261a621a32191602130321096b8b39898b6))).map Grid.toRows)
private def box27686_7_gram339_run32 : Option (Grid 12) := box27686_7_gram339_run32Rows.map Grid.ofRows
private theorem box27686_7_gram339_run32_eq : (box27686_7_gram339_run0.bind (run row27686Orientation.signs 22 0x81b686a561a585a3b19385739143a382b162b2818571537143718261a621a32191602130321096b8b39898b6)) = box27686_7_gram339_run32 := by decide +kernel

private theorem box27686_7_gram339_run : box27686_7_gram337_right.bind (run row27686Orientation.signs 54 0x81b686a561a585a3b19385739143a382b162b2818571537143718261a621a32191602130321096b8b39898b661a587a375a382a3b193a27381732173a3826072b1628732713287a175a18261a62186217621a3216021984021303210a27382732173807387327132a3717031) = box27686_7_gram339_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x81b686a561a585a3b19385739143a382b162b2818571537143718261a621a32191602130321096b8b39898b661a587a375a382a3b193a27381732173a3826072b1628732713287a175a18261a62186217621a3216021984021303210a27382732173807387327132a3717031 box27686_7_gram339_run0_eq (box27686_7_gram339_run32_eq)

def box27686_7_gram339 : Tree 12 := .close 54 0x81b686a561a585a3b19385739143a382b162b2818571537143718261a621a32191602130321096b8b39898b661a587a375a382a3b193a27381732173a3826072b1628732713287a175a18261a62186217621a3216021984021303210a27382732173807387327132a3717031
private theorem box27686_7_gram339_checked : box27686_7_gram339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram337_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram339_run (by decide +kernel)

def box27686_7_gram337 : Tree 12 := .split 25 0x84939853954054715031502198b675a352735371961075a3607284328571537182618621602161a5827387a175a1a621a321 3 7 (-2720120787545) box27686_7_gram338 box27686_7_gram339
private theorem box27686_7_gram337_checked : box27686_7_gram337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram336_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram337_run box27686_7_gram337_left_eq box27686_7_gram337_right_eq box27686_7_gram338_checked box27686_7_gram339_checked

private def box27686_7_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram336_right.bind (run row27686Orientation.signs 20 0x64a182615031a621961061a56472607286715371a051a6216021617587a3a27375a182a1a471a371))).map Grid.toRows)
private def box27686_7_gram340_run0 : Option (Grid 12) := box27686_7_gram340_run0Rows.map Grid.ofRows
private theorem box27686_7_gram340_run0_eq : (box27686_7_gram336_right.bind (run row27686Orientation.signs 20 0x64a182615031a621961061a56472607286715371a051a6216021617587a3a27375a182a1a471a371)) = box27686_7_gram340_run0 := by decide +kernel

private theorem box27686_7_gram340_run : box27686_7_gram336_right.bind (run row27686Orientation.signs 20 0x64a182615031a621961061a56472607286715371a051a6216021617587a3a27375a182a1a471a371) = box27686_7_gram340_run0 :=
  box27686_7_gram340_run0_eq

private def box27686_7_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram340_run0 0 0 3 7 (-2720120787545) false).map Grid.toRows)
private def box27686_7_gram340_left : Option (Grid 12) := box27686_7_gram340_leftRows.map Grid.ofRows
private theorem box27686_7_gram340_left_eq : splitChild? row27686Orientation.signs box27686_7_gram340_run0 0 0 3 7 (-2720120787545) false = box27686_7_gram340_left := by decide +kernel

private def box27686_7_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram340_run0 0 0 3 7 (-2720120787545) true).map Grid.toRows)
private def box27686_7_gram340_right : Option (Grid 12) := box27686_7_gram340_rightRows.map Grid.ofRows
private theorem box27686_7_gram340_right_eq : splitChild? row27686Orientation.signs box27686_7_gram340_run0 0 0 3 7 (-2720120787545) true = box27686_7_gram340_right := by decide +kernel

private def box27686_7_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram340_left.bind (run row27686Orientation.signs 27 0x765475a364936372763264715471a3715371437176217321632121309610321075a3217391436072763271327032a371637153714371))).map Grid.toRows)
private def box27686_7_gram341_run0 : Option (Grid 12) := box27686_7_gram341_run0Rows.map Grid.ofRows
private theorem box27686_7_gram341_run0_eq : (box27686_7_gram340_left.bind (run row27686Orientation.signs 27 0x765475a364936372763264715471a3715371437176217321632121309610321075a3217391436072763271327032a371637153714371)) = box27686_7_gram341_run0 := by decide +kernel

private theorem box27686_7_gram341_run : box27686_7_gram340_left.bind (run row27686Orientation.signs 27 0x765475a364936372763264715471a3715371437176217321632121309610321075a3217391436072763271327032a371637153714371) = box27686_7_gram341_run0 :=
  box27686_7_gram341_run0_eq

def box27686_7_gram341 : Tree 12 := .close 27 0x765475a364936372763264715471a3715371437176217321632121309610321075a3217391436072763271327032a371637153714371
private theorem box27686_7_gram341_checked : box27686_7_gram341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram340_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram341_run (by decide +kernel)

private def box27686_7_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram340_right.bind (run row27686Orientation.signs 32 0x643163216490961063b9b39898b661a5609490a3a983a07398539143a3828571647143718261a62186217621a3216021a940954021309610321098b661a5a273827321739143a38276327132a47154714371a62186216321a021602150212130321087a3a2738273527321737132a371))).map Grid.toRows)
private def box27686_7_gram342_run0 : Option (Grid 12) := box27686_7_gram342_run0Rows.map Grid.ofRows
private theorem box27686_7_gram342_run0_eq : (box27686_7_gram340_right.bind (run row27686Orientation.signs 32 0x643163216490961063b9b39898b661a5609490a3a983a07398539143a3828571647143718261a62186217621a3216021a940954021309610321098b661a5a273827321739143a38276327132a47154714371a62186216321a021602150212130321087a3a2738273527321737132a371)) = box27686_7_gram342_run0 := by decide +kernel

private def box27686_7_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram342_run0.bind (run row27686Orientation.signs 24 0x643163216490961063b9b39898b661a5609490a3a983a07398539143a3828571647143718261a62186217621a3216021))).map Grid.toRows)
private def box27686_7_gram342_run32 : Option (Grid 12) := box27686_7_gram342_run32Rows.map Grid.ofRows
private theorem box27686_7_gram342_run32_eq : (box27686_7_gram342_run0.bind (run row27686Orientation.signs 24 0x643163216490961063b9b39898b661a5609490a3a983a07398539143a3828571647143718261a62186217621a3216021)) = box27686_7_gram342_run32 := by decide +kernel

private theorem box27686_7_gram342_run : box27686_7_gram340_right.bind (run row27686Orientation.signs 56 0x643163216490961063b9b39898b661a5609490a3a983a07398539143a3828571647143718261a62186217621a3216021a940954021309610321098b661a5a273827321739143a38276327132a47154714371a62186216321a021602150212130321087a3a2738273527321737132a371) = box27686_7_gram342_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x643163216490961063b9b39898b661a5609490a3a983a07398539143a3828571647143718261a62186217621a3216021a940954021309610321098b661a5a273827321739143a38276327132a47154714371a62186216321a021602150212130321087a3a2738273527321737132a371 box27686_7_gram342_run0_eq (box27686_7_gram342_run32_eq)

def box27686_7_gram342 : Tree 12 := .close 56 0x643163216490961063b9b39898b661a5609490a3a983a07398539143a3828571647143718261a62186217621a3216021a940954021309610321098b661a5a273827321739143a38276327132a47154714371a62186216321a021602150212130321087a3a2738273527321737132a371
private theorem box27686_7_gram342_checked : box27686_7_gram342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram340_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram342_run (by decide +kernel)

def box27686_7_gram340 : Tree 12 := .split 20 0x64a182615031a621961061a56472607286715371a051a6216021617587a3a27375a182a1a471a371 3 7 (-2720120787545) box27686_7_gram341 box27686_7_gram342
private theorem box27686_7_gram340_checked : box27686_7_gram340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram336_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram340_run box27686_7_gram340_left_eq box27686_7_gram340_right_eq box27686_7_gram341_checked box27686_7_gram342_checked

def box27686_7_gram336 : Tree 12 := .split 44 0x4031762161a59143713243714231a62173212130321061a587a3a27321737132a3714371a62173212130321061a521737132a62173212130321061a5a6212130321061a5a2732173a3717321213032102173732121303210 1 10 (126595891405786) box27686_7_gram337 box27686_7_gram340
private theorem box27686_7_gram336_checked : box27686_7_gram336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram335_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram336_run box27686_7_gram336_left_eq box27686_7_gram336_right_eq box27686_7_gram337_checked box27686_7_gram340_checked

private def box27686_7_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram335_right.bind (run row27686Orientation.signs 32 0x98b6a94096406475617575a3607276326432713287a18671a47164715471a05142315031403176217321602150212130961032106375617587a375a3527321739143a371537143717621732160212130321061a5a67575a376a2a1327132a3715371a62173212130321061a575a3a2732173a321732121303210))).map Grid.toRows)
private def box27686_7_gram343_run0 : Option (Grid 12) := box27686_7_gram343_run0Rows.map Grid.ofRows
private theorem box27686_7_gram343_run0_eq : (box27686_7_gram335_right.bind (run row27686Orientation.signs 32 0x98b6a94096406475617575a3607276326432713287a18671a47164715471a05142315031403176217321602150212130961032106375617587a375a3527321739143a371537143717621732160212130321061a5a67575a376a2a1327132a3715371a62173212130321061a575a3a2732173a321732121303210)) = box27686_7_gram343_run0 := by decide +kernel

private def box27686_7_gram343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram343_run0.bind (run row27686Orientation.signs 29 0x98b6a94096406475617575a3607276326432713287a18671a47164715471a05142315031403176217321602150212130961032106375617587a3))).map Grid.toRows)
private def box27686_7_gram343_run32 : Option (Grid 12) := box27686_7_gram343_run32Rows.map Grid.ofRows
private theorem box27686_7_gram343_run32_eq : (box27686_7_gram343_run0.bind (run row27686Orientation.signs 29 0x98b6a94096406475617575a3607276326432713287a18671a47164715471a05142315031403176217321602150212130961032106375617587a3)) = box27686_7_gram343_run32 := by decide +kernel

private theorem box27686_7_gram343_run : box27686_7_gram335_right.bind (run row27686Orientation.signs 61 0x98b6a94096406475617575a3607276326432713287a18671a47164715471a05142315031403176217321602150212130961032106375617587a375a3527321739143a371537143717621732160212130321061a5a67575a376a2a1327132a3715371a62173212130321061a575a3a2732173a321732121303210) = box27686_7_gram343_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x98b6a94096406475617575a3607276326432713287a18671a47164715471a05142315031403176217321602150212130961032106375617587a375a3527321739143a371537143717621732160212130321061a5a67575a376a2a1327132a3715371a62173212130321061a575a3a2732173a321732121303210 box27686_7_gram343_run0_eq (box27686_7_gram343_run32_eq)

private def box27686_7_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram343_run32 0 0 3 7 (-2720120787545) false).map Grid.toRows)
private def box27686_7_gram343_left : Option (Grid 12) := box27686_7_gram343_leftRows.map Grid.ofRows
private theorem box27686_7_gram343_left_eq : splitChild? row27686Orientation.signs box27686_7_gram343_run32 0 0 3 7 (-2720120787545) false = box27686_7_gram343_left := by decide +kernel

private def box27686_7_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram343_run32 0 0 3 7 (-2720120787545) true).map Grid.toRows)
private def box27686_7_gram343_right : Option (Grid 12) := box27686_7_gram343_rightRows.map Grid.ofRows
private theorem box27686_7_gram343_right_eq : splitChild? row27686Orientation.signs box27686_7_gram343_run32 0 0 3 7 (-2720120787545) true = box27686_7_gram343_right := by decide +kernel

private def box27686_7_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram343_left.bind (run row27686Orientation.signs 32 0x76536372769153719761974197317621916021309610321061a5637575a390a3a983a673a1732173a073914363726072763271327032a3716371537143717031))).map Grid.toRows)
private def box27686_7_gram344_run0 : Option (Grid 12) := box27686_7_gram344_run0Rows.map Grid.ofRows
private theorem box27686_7_gram344_run0_eq : (box27686_7_gram343_left.bind (run row27686Orientation.signs 32 0x76536372769153719761974197317621916021309610321061a5637575a390a3a983a673a1732173a073914363726072763271327032a3716371537143717031)) = box27686_7_gram344_run0 := by decide +kernel

private theorem box27686_7_gram344_run : box27686_7_gram343_left.bind (run row27686Orientation.signs 32 0x76536372769153719761974197317621916021309610321061a5637575a390a3a983a673a1732173a073914363726072763271327032a3716371537143717031) = box27686_7_gram344_run0 :=
  box27686_7_gram344_run0_eq

def box27686_7_gram344 : Tree 12 := .close 32 0x76536372769153719761974197317621916021309610321061a5637575a390a3a983a673a1732173a073914363726072763271327032a3716371537143717031
private theorem box27686_7_gram344_checked : box27686_7_gram344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram343_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram344_run (by decide +kernel)

private def box27686_7_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram343_right.bind (run row27686Orientation.signs 32 0x6394649364714371961063b9b39843a798b661a5637598539543914360727632a13271325471a37153714371a621862176216021954021309610321043a76375617575a38573a2738273a17321737132a371))).map Grid.toRows)
private def box27686_7_gram345_run0 : Option (Grid 12) := box27686_7_gram345_run0Rows.map Grid.ofRows
private theorem box27686_7_gram345_run0_eq : (box27686_7_gram343_right.bind (run row27686Orientation.signs 32 0x6394649364714371961063b9b39843a798b661a5637598539543914360727632a13271325471a37153714371a621862176216021954021309610321043a76375617575a38573a2738273a17321737132a371)) = box27686_7_gram345_run0 := by decide +kernel

private def box27686_7_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram345_run0.bind (run row27686Orientation.signs 9 0x6394649364714371961063b9b39843a798b6))).map Grid.toRows)
private def box27686_7_gram345_run32 : Option (Grid 12) := box27686_7_gram345_run32Rows.map Grid.ofRows
private theorem box27686_7_gram345_run32_eq : (box27686_7_gram345_run0.bind (run row27686Orientation.signs 9 0x6394649364714371961063b9b39843a798b6)) = box27686_7_gram345_run32 := by decide +kernel

private theorem box27686_7_gram345_run : box27686_7_gram343_right.bind (run row27686Orientation.signs 41 0x6394649364714371961063b9b39843a798b661a5637598539543914360727632a13271325471a37153714371a621862176216021954021309610321043a76375617575a38573a2738273a17321737132a371) = box27686_7_gram345_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x6394649364714371961063b9b39843a798b661a5637598539543914360727632a13271325471a37153714371a621862176216021954021309610321043a76375617575a38573a2738273a17321737132a371 box27686_7_gram345_run0_eq (box27686_7_gram345_run32_eq)

def box27686_7_gram345 : Tree 12 := .close 41 0x6394649364714371961063b9b39843a798b661a5637598539543914360727632a13271325471a37153714371a621862176216021954021309610321043a76375617575a38573a2738273a17321737132a371
private theorem box27686_7_gram345_checked : box27686_7_gram345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram343_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram345_run (by decide +kernel)

def box27686_7_gram343 : Tree 12 := .split 61 0x98b6a94096406475617575a3607276326432713287a18671a47164715471a05142315031403176217321602150212130961032106375617587a375a3527321739143a371537143717621732160212130321061a5a67575a376a2a1327132a3715371a62173212130321061a575a3a2732173a321732121303210 3 7 (-2720120787545) box27686_7_gram344 box27686_7_gram345
private theorem box27686_7_gram343_checked : box27686_7_gram343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram335_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram343_run box27686_7_gram343_left_eq box27686_7_gram343_right_eq box27686_7_gram344_checked box27686_7_gram345_checked

def box27686_7_gram335 : Tree 12 := .split 40 0x954121737653637243725471537142317321213032102130321043a775a3a17321737132a371537173212130321075a3217371327321632121303210217321303210a9742173a4713270a37197317031 1 10 (141875789378470) box27686_7_gram336 box27686_7_gram343
theorem box27686_7_gram335_checked : box27686_7_gram335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram235_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram335_run box27686_7_gram335_left_eq box27686_7_gram335_right_eq box27686_7_gram336_checked box27686_7_gram343_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
