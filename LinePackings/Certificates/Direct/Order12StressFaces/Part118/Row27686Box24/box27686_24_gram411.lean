module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram405_right.bind (run row27686Orientation.signs 20 0x2130321043a72173713275a1a471a371213032102173713221303210217321303210217321303210))).map Grid.toRows)
private def box27686_24_gram411_run0 : Option (Grid 12) := box27686_24_gram411_run0Rows.map Grid.ofRows
private theorem box27686_24_gram411_run0_eq : (box27686_24_gram405_right.bind (run row27686Orientation.signs 20 0x2130321043a72173713275a1a471a371213032102173713221303210217321303210217321303210)) = box27686_24_gram411_run0 := by decide +kernel

private theorem box27686_24_gram411_run : box27686_24_gram405_right.bind (run row27686Orientation.signs 20 0x2130321043a72173713275a1a471a371213032102173713221303210217321303210217321303210) = box27686_24_gram411_run0 :=
  box27686_24_gram411_run0_eq

private def box27686_24_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram411_run0 0 0 1 7 (-57107456732643) false).map Grid.toRows)
private def box27686_24_gram411_left : Option (Grid 12) := box27686_24_gram411_leftRows.map Grid.ofRows
private theorem box27686_24_gram411_left_eq : splitChild? row27686Orientation.signs box27686_24_gram411_run0 0 0 1 7 (-57107456732643) false = box27686_24_gram411_left := by decide +kernel

private def box27686_24_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram411_run0 0 0 1 7 (-57107456732643) true).map Grid.toRows)
private def box27686_24_gram411_right : Option (Grid 12) := box27686_24_gram411_rightRows.map Grid.ofRows
private theorem box27686_24_gram411_right_eq : splitChild? row27686Orientation.signs box27686_24_gram411_run0 0 0 1 7 (-57107456732643) true = box27686_24_gram411_right := by decide +kernel

private def box27686_24_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram411_left.bind (run row27686Orientation.signs 7 0x63204031a974914387a143719731))).map Grid.toRows)
private def box27686_24_gram412_run0 : Option (Grid 12) := box27686_24_gram412_run0Rows.map Grid.ofRows
private theorem box27686_24_gram412_run0_eq : (box27686_24_gram411_left.bind (run row27686Orientation.signs 7 0x63204031a974914387a143719731)) = box27686_24_gram412_run0 := by decide +kernel

private theorem box27686_24_gram412_run : box27686_24_gram411_left.bind (run row27686Orientation.signs 7 0x63204031a974914387a143719731) = box27686_24_gram412_run0 :=
  box27686_24_gram412_run0_eq

private def box27686_24_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram412_run0 0 0 3 7 (-16201502563272) false).map Grid.toRows)
private def box27686_24_gram412_left : Option (Grid 12) := box27686_24_gram412_leftRows.map Grid.ofRows
private theorem box27686_24_gram412_left_eq : splitChild? row27686Orientation.signs box27686_24_gram412_run0 0 0 3 7 (-16201502563272) false = box27686_24_gram412_left := by decide +kernel

private def box27686_24_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram412_run0 0 0 3 7 (-16201502563272) true).map Grid.toRows)
private def box27686_24_gram412_right : Option (Grid 12) := box27686_24_gram412_rightRows.map Grid.ofRows
private theorem box27686_24_gram412_right_eq : splitChild? row27686Orientation.signs box27686_24_gram412_run0 0 0 3 7 (-16201502563272) true = box27686_24_gram412_right := by decide +kernel

private def box27686_24_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram412_left.bind (run row27686Orientation.signs 23 0x2173a07370329140213032109574a273827352732173547140312130321075a3217376539143a371537143717031))).map Grid.toRows)
private def box27686_24_gram413_run0 : Option (Grid 12) := box27686_24_gram413_run0Rows.map Grid.ofRows
private theorem box27686_24_gram413_run0_eq : (box27686_24_gram412_left.bind (run row27686Orientation.signs 23 0x2173a07370329140213032109574a273827352732173547140312130321075a3217376539143a371537143717031)) = box27686_24_gram413_run0 := by decide +kernel

private theorem box27686_24_gram413_run : box27686_24_gram412_left.bind (run row27686Orientation.signs 23 0x2173a07370329140213032109574a273827352732173547140312130321075a3217376539143a371537143717031) = box27686_24_gram413_run0 :=
  box27686_24_gram413_run0_eq

private def box27686_24_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram413_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram413_left : Option (Grid 12) := box27686_24_gram413_leftRows.map Grid.ofRows
private theorem box27686_24_gram413_left_eq : splitChild? row27686Orientation.signs box27686_24_gram413_run0 0 0 1 10 (106133392324145) false = box27686_24_gram413_left := by decide +kernel

private def box27686_24_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram413_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram413_right : Option (Grid 12) := box27686_24_gram413_rightRows.map Grid.ofRows
private theorem box27686_24_gram413_right_eq : splitChild? row27686Orientation.signs box27686_24_gram413_run0 0 0 1 10 (106133392324145) true = box27686_24_gram413_right := by decide +kernel

private def box27686_24_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram413_left.bind (run row27686Orientation.signs 32 0x862186b961a996b898b682738173615287a196a1a6218621a94098408493a9838273527381738073615287a184a15371984082a38493a2735273817321738073985395438532843287a175a154a182a1a471a3714231a02121303210))).map Grid.toRows)
private def box27686_24_gram414_run0 : Option (Grid 12) := box27686_24_gram414_run0Rows.map Grid.ofRows
private theorem box27686_24_gram414_run0_eq : (box27686_24_gram413_left.bind (run row27686Orientation.signs 32 0x862186b961a996b898b682738173615287a196a1a6218621a94098408493a9838273527381738073615287a184a15371984082a38493a2735273817321738073985395438532843287a175a154a182a1a471a3714231a02121303210)) = box27686_24_gram414_run0 := by decide +kernel

private def box27686_24_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram414_run0.bind (run row27686Orientation.signs 14 0x862186b961a996b898b682738173615287a196a1a6218621a9409840))).map Grid.toRows)
private def box27686_24_gram414_run32 : Option (Grid 12) := box27686_24_gram414_run32Rows.map Grid.ofRows
private theorem box27686_24_gram414_run32_eq : (box27686_24_gram414_run0.bind (run row27686Orientation.signs 14 0x862186b961a996b898b682738173615287a196a1a6218621a9409840)) = box27686_24_gram414_run32 := by decide +kernel

private theorem box27686_24_gram414_run : box27686_24_gram413_left.bind (run row27686Orientation.signs 46 0x862186b961a996b898b682738173615287a196a1a6218621a94098408493a9838273527381738073615287a184a15371984082a38493a2735273817321738073985395438532843287a175a154a182a1a471a3714231a02121303210) = box27686_24_gram414_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x862186b961a996b898b682738173615287a196a1a6218621a94098408493a9838273527381738073615287a184a15371984082a38493a2735273817321738073985395438532843287a175a154a182a1a471a3714231a02121303210 box27686_24_gram414_run0_eq (box27686_24_gram414_run32_eq)

def box27686_24_gram414 : Tree 12 := .close 46 0x862186b961a996b898b682738173615287a196a1a6218621a94098408493a9838273527381738073615287a184a15371984082a38493a2735273817321738073985395438532843287a175a154a182a1a471a3714231a02121303210
private theorem box27686_24_gram414_checked : box27686_24_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram413_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram414_run (by decide +kernel)

private def box27686_24_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram413_right.bind (run row27686Orientation.signs 20 0x76326352615252738432537142316321a940321087a382732173a07387a175a1a471a37121303210))).map Grid.toRows)
private def box27686_24_gram415_run0 : Option (Grid 12) := box27686_24_gram415_run0Rows.map Grid.ofRows
private theorem box27686_24_gram415_run0_eq : (box27686_24_gram413_right.bind (run row27686Orientation.signs 20 0x76326352615252738432537142316321a940321087a382732173a07387a175a1a471a37121303210)) = box27686_24_gram415_run0 := by decide +kernel

private theorem box27686_24_gram415_run : box27686_24_gram413_right.bind (run row27686Orientation.signs 20 0x76326352615252738432537142316321a940321087a382732173a07387a175a1a471a37121303210) = box27686_24_gram415_run0 :=
  box27686_24_gram415_run0_eq

private def box27686_24_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram415_run0 0 0 1 7 (-64575017919890) false).map Grid.toRows)
private def box27686_24_gram415_left : Option (Grid 12) := box27686_24_gram415_leftRows.map Grid.ofRows
private theorem box27686_24_gram415_left_eq : splitChild? row27686Orientation.signs box27686_24_gram415_run0 0 0 1 7 (-64575017919890) false = box27686_24_gram415_left := by decide +kernel

private def box27686_24_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram415_run0 0 0 1 7 (-64575017919890) true).map Grid.toRows)
private def box27686_24_gram415_right : Option (Grid 12) := box27686_24_gram415_rightRows.map Grid.ofRows
private theorem box27686_24_gram415_right_eq : splitChild? row27686Orientation.signs box27686_24_gram415_run0 0 0 1 7 (-64575017919890) true = box27686_24_gram415_right := by decide +kernel

private def box27686_24_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram415_left.bind (run row27686Orientation.signs 32 0x8621619086b996b898b686a561a596a385a382a390a3a693a98385738273817363525371a621a9409840961087a375a390a380a38493a983a2735273a07380739853954391436372607275a184a18571a47184715471a3715371437170317621))).map Grid.toRows)
private def box27686_24_gram416_run0 : Option (Grid 12) := box27686_24_gram416_run0Rows.map Grid.ofRows
private theorem box27686_24_gram416_run0_eq : (box27686_24_gram415_left.bind (run row27686Orientation.signs 32 0x8621619086b996b898b686a561a596a385a382a390a3a693a98385738273817363525371a621a9409840961087a375a390a380a38493a983a2735273a07380739853954391436372607275a184a18571a47184715471a3715371437170317621)) = box27686_24_gram416_run0 := by decide +kernel

private def box27686_24_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram416_run0.bind (run row27686Orientation.signs 16 0x8621619086b996b898b686a561a596a385a382a390a3a693a983857382738173))).map Grid.toRows)
private def box27686_24_gram416_run32 : Option (Grid 12) := box27686_24_gram416_run32Rows.map Grid.ofRows
private theorem box27686_24_gram416_run32_eq : (box27686_24_gram416_run0.bind (run row27686Orientation.signs 16 0x8621619086b996b898b686a561a596a385a382a390a3a693a983857382738173)) = box27686_24_gram416_run32 := by decide +kernel

private theorem box27686_24_gram416_run : box27686_24_gram415_left.bind (run row27686Orientation.signs 48 0x8621619086b996b898b686a561a596a385a382a390a3a693a98385738273817363525371a621a9409840961087a375a390a380a38493a983a2735273a07380739853954391436372607275a184a18571a47184715471a3715371437170317621) = box27686_24_gram416_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x8621619086b996b898b686a561a596a385a382a390a3a693a98385738273817363525371a621a9409840961087a375a390a380a38493a983a2735273a07380739853954391436372607275a184a18571a47184715471a3715371437170317621 box27686_24_gram416_run0_eq (box27686_24_gram416_run32_eq)

def box27686_24_gram416 : Tree 12 := .close 48 0x8621619086b996b898b686a561a596a385a382a390a3a693a98385738273817363525371a621a9409840961087a375a390a380a38493a983a2735273a07380739853954391436372607275a184a18571a47184715471a3715371437170317621
private theorem box27686_24_gram416_checked : box27686_24_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram415_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram416_run (by decide +kernel)

private def box27686_24_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram415_right.bind (run row27686Orientation.signs 32 0x409898b686a596a385a3a693a98398738073a6536372635285718471a3715371973176217321a9409840914021309610321061a587a375a390a380a38493a98352732173a07380739853a6539543914363726072703287a175a18571a4718471a371537143713271a0714071703176217321))).map Grid.toRows)
private def box27686_24_gram417_run0 : Option (Grid 12) := box27686_24_gram417_run0Rows.map Grid.ofRows
private theorem box27686_24_gram417_run0_eq : (box27686_24_gram415_right.bind (run row27686Orientation.signs 32 0x409898b686a596a385a3a693a98398738073a6536372635285718471a3715371973176217321a9409840914021309610321061a587a375a390a380a38493a98352732173a07380739853a6539543914363726072703287a175a18571a4718471a371537143713271a0714071703176217321)) = box27686_24_gram417_run0 := by decide +kernel

private def box27686_24_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram417_run0.bind (run row27686Orientation.signs 25 0x409898b686a596a385a3a693a98398738073a6536372635285718471a3715371973176217321a94098409140213096103210))).map Grid.toRows)
private def box27686_24_gram417_run32 : Option (Grid 12) := box27686_24_gram417_run32Rows.map Grid.ofRows
private theorem box27686_24_gram417_run32_eq : (box27686_24_gram417_run0.bind (run row27686Orientation.signs 25 0x409898b686a596a385a3a693a98398738073a6536372635285718471a3715371973176217321a94098409140213096103210)) = box27686_24_gram417_run32 := by decide +kernel

private theorem box27686_24_gram417_run : box27686_24_gram415_right.bind (run row27686Orientation.signs 57 0x409898b686a596a385a3a693a98398738073a6536372635285718471a3715371973176217321a9409840914021309610321061a587a375a390a380a38493a98352732173a07380739853a6539543914363726072703287a175a18571a4718471a371537143713271a0714071703176217321) = box27686_24_gram417_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x409898b686a596a385a3a693a98398738073a6536372635285718471a3715371973176217321a9409840914021309610321061a587a375a390a380a38493a98352732173a07380739853a6539543914363726072703287a175a18571a4718471a371537143713271a0714071703176217321 box27686_24_gram417_run0_eq (box27686_24_gram417_run32_eq)

def box27686_24_gram417 : Tree 12 := .close 57 0x409898b686a596a385a3a693a98398738073a6536372635285718471a3715371973176217321a9409840914021309610321061a587a375a390a380a38493a98352732173a07380739853a6539543914363726072703287a175a18571a4718471a371537143713271a0714071703176217321
private theorem box27686_24_gram417_checked : box27686_24_gram417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram415_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram417_run (by decide +kernel)

def box27686_24_gram415 : Tree 12 := .split 20 0x76326352615252738432537142316321a940321087a382732173a07387a175a1a471a37121303210 1 7 (-64575017919890) box27686_24_gram416 box27686_24_gram417
private theorem box27686_24_gram415_checked : box27686_24_gram415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram413_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram415_run box27686_24_gram415_left_eq box27686_24_gram415_right_eq box27686_24_gram416_checked box27686_24_gram417_checked

def box27686_24_gram413 : Tree 12 := .split 23 0x2173a07370329140213032109574a273827352732173547140312130321075a3217376539143a371537143717031 1 10 (106133392324145) box27686_24_gram414 box27686_24_gram415
private theorem box27686_24_gram413_checked : box27686_24_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram412_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram413_run box27686_24_gram413_left_eq box27686_24_gram413_right_eq box27686_24_gram414_checked box27686_24_gram415_checked

private def box27686_24_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram412_right.bind (run row27686Orientation.signs 18 0x213032102173703221303210957421738571547153712130321075a32173a37197317031))).map Grid.toRows)
private def box27686_24_gram418_run0 : Option (Grid 12) := box27686_24_gram418_run0Rows.map Grid.ofRows
private theorem box27686_24_gram418_run0_eq : (box27686_24_gram412_right.bind (run row27686Orientation.signs 18 0x213032102173703221303210957421738571547153712130321075a32173a37197317031)) = box27686_24_gram418_run0 := by decide +kernel

private theorem box27686_24_gram418_run : box27686_24_gram412_right.bind (run row27686Orientation.signs 18 0x213032102173703221303210957421738571547153712130321075a32173a37197317031) = box27686_24_gram418_run0 :=
  box27686_24_gram418_run0_eq

private def box27686_24_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram418_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram418_left : Option (Grid 12) := box27686_24_gram418_leftRows.map Grid.ofRows
private theorem box27686_24_gram418_left_eq : splitChild? row27686Orientation.signs box27686_24_gram418_run0 0 0 1 10 (106133392324145) false = box27686_24_gram418_left := by decide +kernel

private def box27686_24_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram418_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram418_right : Option (Grid 12) := box27686_24_gram418_rightRows.map Grid.ofRows
private theorem box27686_24_gram418_right_eq : splitChild? row27686Orientation.signs box27686_24_gram418_run0 0 0 1 10 (106133392324145) true = box27686_24_gram418_right := by decide +kernel

private def box27686_24_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram418_left.bind (run row27686Orientation.signs 32 0x6394649396a164a1a691a68164818471a62186216321619086b996b864a591748493a983978382738173607263526152763287a196a1a62186217621a94098408493a98382735273817380736352615287a184a15371984084938473a27352738173a073807398537653954387a175a154a1a471a3713210))).map Grid.toRows)
private def box27686_24_gram419_run0 : Option (Grid 12) := box27686_24_gram419_run0Rows.map Grid.ofRows
private theorem box27686_24_gram419_run0_eq : (box27686_24_gram418_left.bind (run row27686Orientation.signs 32 0x6394649396a164a1a691a68164818471a62186216321619086b996b864a591748493a983978382738173607263526152763287a196a1a62186217621a94098408493a98382735273817380736352615287a184a15371984084938473a27352738173a073807398537653954387a175a154a1a471a3713210)) = box27686_24_gram419_run0 := by decide +kernel

private def box27686_24_gram419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram419_run0.bind (run row27686Orientation.signs 28 0x6394649396a164a1a691a68164818471a62186216321619086b996b864a591748493a983978382738173607263526152763287a196a1a621))).map Grid.toRows)
private def box27686_24_gram419_run32 : Option (Grid 12) := box27686_24_gram419_run32Rows.map Grid.ofRows
private theorem box27686_24_gram419_run32_eq : (box27686_24_gram419_run0.bind (run row27686Orientation.signs 28 0x6394649396a164a1a691a68164818471a62186216321619086b996b864a591748493a983978382738173607263526152763287a196a1a621)) = box27686_24_gram419_run32 := by decide +kernel

private theorem box27686_24_gram419_run : box27686_24_gram418_left.bind (run row27686Orientation.signs 60 0x6394649396a164a1a691a68164818471a62186216321619086b996b864a591748493a983978382738173607263526152763287a196a1a62186217621a94098408493a98382735273817380736352615287a184a15371984084938473a27352738173a073807398537653954387a175a154a1a471a3713210) = box27686_24_gram419_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x6394649396a164a1a691a68164818471a62186216321619086b996b864a591748493a983978382738173607263526152763287a196a1a62186217621a94098408493a98382735273817380736352615287a184a15371984084938473a27352738173a073807398537653954387a175a154a1a471a3713210 box27686_24_gram419_run0_eq (box27686_24_gram419_run32_eq)

def box27686_24_gram419 : Tree 12 := .close 60 0x6394649396a164a1a691a68164818471a62186216321619086b996b864a591748493a983978382738173607263526152763287a196a1a62186217621a94098408493a98382735273817380736352615287a184a15371984084938473a27352738173a073807398537653954387a175a154a1a471a3713210
private theorem box27686_24_gram419_checked : box27686_24_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram418_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram419_run (by decide +kernel)

private def box27686_24_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram418_right.bind (run row27686Orientation.signs 32 0x96b898408493847186219840849382738173807384716152843287a1a940984082a384938473827352738173807398537653954385715471537187a3a273a07375a1a471a3714231))).map Grid.toRows)
private def box27686_24_gram420_run0 : Option (Grid 12) := box27686_24_gram420_run0Rows.map Grid.ofRows
private theorem box27686_24_gram420_run0_eq : (box27686_24_gram418_right.bind (run row27686Orientation.signs 32 0x96b898408493847186219840849382738173807384716152843287a1a940984082a384938473827352738173807398537653954385715471537187a3a273a07375a1a471a3714231)) = box27686_24_gram420_run0 := by decide +kernel

private def box27686_24_gram420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram420_run0.bind (run row27686Orientation.signs 4 0x96b8984084938471))).map Grid.toRows)
private def box27686_24_gram420_run32 : Option (Grid 12) := box27686_24_gram420_run32Rows.map Grid.ofRows
private theorem box27686_24_gram420_run32_eq : (box27686_24_gram420_run0.bind (run row27686Orientation.signs 4 0x96b8984084938471)) = box27686_24_gram420_run32 := by decide +kernel

private theorem box27686_24_gram420_run : box27686_24_gram418_right.bind (run row27686Orientation.signs 36 0x96b898408493847186219840849382738173807384716152843287a1a940984082a384938473827352738173807398537653954385715471537187a3a273a07375a1a471a3714231) = box27686_24_gram420_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x96b898408493847186219840849382738173807384716152843287a1a940984082a384938473827352738173807398537653954385715471537187a3a273a07375a1a471a3714231 box27686_24_gram420_run0_eq (box27686_24_gram420_run32_eq)

private def box27686_24_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram420_run32 0 0 1 7 (-64575017919890) false).map Grid.toRows)
private def box27686_24_gram420_left : Option (Grid 12) := box27686_24_gram420_leftRows.map Grid.ofRows
private theorem box27686_24_gram420_left_eq : splitChild? row27686Orientation.signs box27686_24_gram420_run32 0 0 1 7 (-64575017919890) false = box27686_24_gram420_left := by decide +kernel

private def box27686_24_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram420_run32 0 0 1 7 (-64575017919890) true).map Grid.toRows)
private def box27686_24_gram420_right : Option (Grid 12) := box27686_24_gram420_rightRows.map Grid.ofRows
private theorem box27686_24_gram420_right_eq : splitChild? row27686Orientation.signs box27686_24_gram420_run32 0 0 1 7 (-64575017919890) true = box27686_24_gram420_right := by decide +kernel

private def box27686_24_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram420_left.bind (run row27686Orientation.signs 27 0x63a996b863b8b39898b69873635296a153719731a6218621a940984097a387a382a3a983a2735273a073914375a184a1a471a3714371))).map Grid.toRows)
private def box27686_24_gram421_run0 : Option (Grid 12) := box27686_24_gram421_run0Rows.map Grid.ofRows
private theorem box27686_24_gram421_run0_eq : (box27686_24_gram420_left.bind (run row27686Orientation.signs 27 0x63a996b863b8b39898b69873635296a153719731a6218621a940984097a387a382a3a983a2735273a073914375a184a1a471a3714371)) = box27686_24_gram421_run0 := by decide +kernel

private theorem box27686_24_gram421_run : box27686_24_gram420_left.bind (run row27686Orientation.signs 27 0x63a996b863b8b39898b69873635296a153719731a6218621a940984097a387a382a3a983a2735273a073914375a184a1a471a3714371) = box27686_24_gram421_run0 :=
  box27686_24_gram421_run0_eq

def box27686_24_gram421 : Tree 12 := .close 27 0x63a996b863b8b39898b69873635296a153719731a6218621a940984097a387a382a3a983a2735273a073914375a184a1a471a3714371
private theorem box27686_24_gram421_checked : box27686_24_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram420_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram421_run (by decide +kernel)

private def box27686_24_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram420_right.bind (run row27686Orientation.signs 32 0x63a996b898b696a3a9836372635296715371a62186217621a940984021303210617575a382a390a380a38493a983a2738273527381732173a073807387a175a1a4718471a3715371437170317621))).map Grid.toRows)
private def box27686_24_gram422_run0 : Option (Grid 12) := box27686_24_gram422_run0Rows.map Grid.ofRows
private theorem box27686_24_gram422_run0_eq : (box27686_24_gram420_right.bind (run row27686Orientation.signs 32 0x63a996b898b696a3a9836372635296715371a62186217621a940984021303210617575a382a390a380a38493a983a2738273527381732173a073807387a175a1a4718471a3715371437170317621)) = box27686_24_gram422_run0 := by decide +kernel

private def box27686_24_gram422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram422_run0.bind (run row27686Orientation.signs 7 0x63a996b898b696a3a98363726352))).map Grid.toRows)
private def box27686_24_gram422_run32 : Option (Grid 12) := box27686_24_gram422_run32Rows.map Grid.ofRows
private theorem box27686_24_gram422_run32_eq : (box27686_24_gram422_run0.bind (run row27686Orientation.signs 7 0x63a996b898b696a3a98363726352)) = box27686_24_gram422_run32 := by decide +kernel

private theorem box27686_24_gram422_run : box27686_24_gram420_right.bind (run row27686Orientation.signs 39 0x63a996b898b696a3a9836372635296715371a62186217621a940984021303210617575a382a390a380a38493a983a2738273527381732173a073807387a175a1a4718471a3715371437170317621) = box27686_24_gram422_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63a996b898b696a3a9836372635296715371a62186217621a940984021303210617575a382a390a380a38493a983a2738273527381732173a073807387a175a1a4718471a3715371437170317621 box27686_24_gram422_run0_eq (box27686_24_gram422_run32_eq)

def box27686_24_gram422 : Tree 12 := .close 39 0x63a996b898b696a3a9836372635296715371a62186217621a940984021303210617575a382a390a380a38493a983a2738273527381732173a073807387a175a1a4718471a3715371437170317621
private theorem box27686_24_gram422_checked : box27686_24_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram420_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram422_run (by decide +kernel)

def box27686_24_gram420 : Tree 12 := .split 36 0x96b898408493847186219840849382738173807384716152843287a1a940984082a384938473827352738173807398537653954385715471537187a3a273a07375a1a471a3714231 1 7 (-64575017919890) box27686_24_gram421 box27686_24_gram422
private theorem box27686_24_gram420_checked : box27686_24_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram418_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram420_run box27686_24_gram420_left_eq box27686_24_gram420_right_eq box27686_24_gram421_checked box27686_24_gram422_checked

def box27686_24_gram418 : Tree 12 := .split 18 0x213032102173703221303210957421738571547153712130321075a32173a37197317031 1 10 (106133392324145) box27686_24_gram419 box27686_24_gram420
private theorem box27686_24_gram418_checked : box27686_24_gram418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram412_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram418_run box27686_24_gram418_left_eq box27686_24_gram418_right_eq box27686_24_gram419_checked box27686_24_gram420_checked

def box27686_24_gram412 : Tree 12 := .split 7 0x63204031a974914387a143719731 3 7 (-16201502563272) box27686_24_gram413 box27686_24_gram418
private theorem box27686_24_gram412_checked : box27686_24_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram411_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram412_run box27686_24_gram412_left_eq box27686_24_gram412_right_eq box27686_24_gram413_checked box27686_24_gram418_checked

private def box27686_24_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram411_right.bind (run row27686Orientation.signs 32 0x6490645096b898b686a585a396738573507398539743964395439043647263726072635276327032967185715471a3715371437142713271507140719741423170314031a62176217321632191402130321040a7957487a375a3a27352732173914361527132703287a175a1a471a371537143713271a071973140317321a021502121307120321075a3a27352732173a07376536372703275a15471a37153714371327170317321))).map Grid.toRows)
private def box27686_24_gram423_run0 : Option (Grid 12) := box27686_24_gram423_run0Rows.map Grid.ofRows
private theorem box27686_24_gram423_run0_eq : (box27686_24_gram411_right.bind (run row27686Orientation.signs 32 0x6490645096b898b686a585a396738573507398539743964395439043647263726072635276327032967185715471a3715371437142713271507140719741423170314031a62176217321632191402130321040a7957487a375a3a27352732173914361527132703287a175a1a471a371537143713271a071973140317321a021502121307120321075a3a27352732173a07376536372703275a15471a37153714371327170317321)) = box27686_24_gram423_run0 := by decide +kernel

private def box27686_24_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram423_run0.bind (run row27686Orientation.signs 32 0x6490645096b898b686a585a396738573507398539743964395439043647263726072635276327032967185715471a3715371437142713271507140719741423170314031a62176217321632191402130321040a7957487a375a3a273527321739143615271327032))).map Grid.toRows)
private def box27686_24_gram423_run32 : Option (Grid 12) := box27686_24_gram423_run32Rows.map Grid.ofRows
private theorem box27686_24_gram423_run32_eq : (box27686_24_gram423_run0.bind (run row27686Orientation.signs 32 0x6490645096b898b686a585a396738573507398539743964395439043647263726072635276327032967185715471a3715371437142713271507140719741423170314031a62176217321632191402130321040a7957487a375a3a273527321739143615271327032)) = box27686_24_gram423_run32 := by decide +kernel

private def box27686_24_gram423_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram423_run32.bind (run row27686Orientation.signs 20 0x6490645096b898b686a585a396738573507398539743964395439043647263726072635276327032))).map Grid.toRows)
private def box27686_24_gram423_run64 : Option (Grid 12) := box27686_24_gram423_run64Rows.map Grid.ofRows
private theorem box27686_24_gram423_run64_eq : (box27686_24_gram423_run32.bind (run row27686Orientation.signs 20 0x6490645096b898b686a585a396738573507398539743964395439043647263726072635276327032)) = box27686_24_gram423_run64 := by decide +kernel

private theorem box27686_24_gram423_run : box27686_24_gram411_right.bind (run row27686Orientation.signs 84 0x6490645096b898b686a585a396738573507398539743964395439043647263726072635276327032967185715471a3715371437142713271507140719741423170314031a62176217321632191402130321040a7957487a375a3a27352732173914361527132703287a175a1a471a371537143713271a071973140317321a021502121307120321075a3a27352732173a07376536372703275a15471a37153714371327170317321) = box27686_24_gram423_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x6490645096b898b686a585a396738573507398539743964395439043647263726072635276327032967185715471a3715371437142713271507140719741423170314031a62176217321632191402130321040a7957487a375a3a27352732173914361527132703287a175a1a471a371537143713271a071973140317321a021502121307120321075a3a27352732173a07376536372703275a15471a37153714371327170317321 box27686_24_gram423_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x6490645096b898b686a585a396738573507398539743964395439043647263726072635276327032967185715471a3715371437142713271507140719741423170314031a62176217321632191402130321040a7957487a375a3a273527321739143615271327032 box27686_24_gram423_run32_eq (box27686_24_gram423_run64_eq))

def box27686_24_gram423 : Tree 12 := .close 84 0x6490645096b898b686a585a396738573507398539743964395439043647263726072635276327032967185715471a3715371437142713271507140719741423170314031a62176217321632191402130321040a7957487a375a3a27352732173914361527132703287a175a1a471a371537143713271a071973140317321a021502121307120321075a3a27352732173a07376536372703275a15471a37153714371327170317321
private theorem box27686_24_gram423_checked : box27686_24_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram411_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram423_run (by decide +kernel)

def box27686_24_gram411 : Tree 12 := .split 20 0x2130321043a72173713275a1a471a371213032102173713221303210217321303210217321303210 1 7 (-57107456732643) box27686_24_gram412 box27686_24_gram423
theorem box27686_24_gram411_checked : box27686_24_gram411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram405_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram411_run box27686_24_gram411_left_eq box27686_24_gram411_right_eq box27686_24_gram412_checked box27686_24_gram423_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
