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
private def box27686_15_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram336_right.bind (run row27686Orientation.signs 12 0x527332102173504150312130321053712130217387a175a1))).map Grid.toRows)
private def box27686_15_gram350_run0 : Option (Grid 12) := box27686_15_gram350_run0Rows.map Grid.ofRows
private theorem box27686_15_gram350_run0_eq : (box27686_15_gram336_right.bind (run row27686Orientation.signs 12 0x527332102173504150312130321053712130217387a175a1)) = box27686_15_gram350_run0 := by decide +kernel

private theorem box27686_15_gram350_run : box27686_15_gram336_right.bind (run row27686Orientation.signs 12 0x527332102173504150312130321053712130217387a175a1) = box27686_15_gram350_run0 :=
  box27686_15_gram350_run0_eq

private def box27686_15_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram350_run0 0 0 3 7 (-20338269811481) false).map Grid.toRows)
private def box27686_15_gram350_left : Option (Grid 12) := box27686_15_gram350_leftRows.map Grid.ofRows
private theorem box27686_15_gram350_left_eq : splitChild? row27686Orientation.signs box27686_15_gram350_run0 0 0 3 7 (-20338269811481) false = box27686_15_gram350_left := by decide +kernel

private def box27686_15_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram350_run0 0 0 3 7 (-20338269811481) true).map Grid.toRows)
private def box27686_15_gram350_right : Option (Grid 12) := box27686_15_gram350_rightRows.map Grid.ofRows
private theorem box27686_15_gram350_right_eq : splitChild? row27686Orientation.signs box27686_15_gram350_run0 0 0 3 7 (-20338269811481) true = box27686_15_gram350_right := by decide +kernel

private def box27686_15_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram350_left.bind (run row27686Orientation.signs 30 0x21303210527321733210a27321736352213032105273217391402130321075a321735371a031403121306320321087a375a3217391436052a3714371))).map Grid.toRows)
private def box27686_15_gram351_run0 : Option (Grid 12) := box27686_15_gram351_run0Rows.map Grid.ofRows
private theorem box27686_15_gram351_run0_eq : (box27686_15_gram350_left.bind (run row27686Orientation.signs 30 0x21303210527321733210a27321736352213032105273217391402130321075a321735371a031403121306320321087a375a3217391436052a3714371)) = box27686_15_gram351_run0 := by decide +kernel

private theorem box27686_15_gram351_run : box27686_15_gram350_left.bind (run row27686Orientation.signs 30 0x21303210527321733210a27321736352213032105273217391402130321075a321735371a031403121306320321087a375a3217391436052a3714371) = box27686_15_gram351_run0 :=
  box27686_15_gram351_run0_eq

private def box27686_15_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram351_run0 0 0 1 7 (-79518198899638) false).map Grid.toRows)
private def box27686_15_gram351_left : Option (Grid 12) := box27686_15_gram351_leftRows.map Grid.ofRows
private theorem box27686_15_gram351_left_eq : splitChild? row27686Orientation.signs box27686_15_gram351_run0 0 0 1 7 (-79518198899638) false = box27686_15_gram351_left := by decide +kernel

private def box27686_15_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram351_run0 0 0 1 7 (-79518198899638) true).map Grid.toRows)
private def box27686_15_gram351_right : Option (Grid 12) := box27686_15_gram351_rightRows.map Grid.ofRows
private theorem box27686_15_gram351_right_eq : splitChild? row27686Orientation.signs box27686_15_gram351_run0 0 0 1 7 (-79518198899638) true = box27686_15_gram351_right := by decide +kernel

private def box27686_15_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram351_left.bind (run row27686Orientation.signs 32 0x76a5a695a965a693a9739573a95395626352769195716371973197409140961096b861a592a3a9739873a2735273a65390436352605276329871503140318621a94097402130321061a587a375a3a983827352732173a0735073a65391439043635275a182a1a37153714371974170313210))).map Grid.toRows)
private def box27686_15_gram352_run0 : Option (Grid 12) := box27686_15_gram352_run0Rows.map Grid.ofRows
private theorem box27686_15_gram352_run0_eq : (box27686_15_gram351_left.bind (run row27686Orientation.signs 32 0x76a5a695a965a693a9739573a95395626352769195716371973197409140961096b861a592a3a9739873a2735273a65390436352605276329871503140318621a94097402130321061a587a375a3a983827352732173a0735073a65391439043635275a182a1a37153714371974170313210)) = box27686_15_gram352_run0 := by decide +kernel

private def box27686_15_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram352_run0.bind (run row27686Orientation.signs 25 0x76a5a695a965a693a9739573a95395626352769195716371973197409140961096b861a592a3a9739873a2735273a6539043))).map Grid.toRows)
private def box27686_15_gram352_run32 : Option (Grid 12) := box27686_15_gram352_run32Rows.map Grid.ofRows
private theorem box27686_15_gram352_run32_eq : (box27686_15_gram352_run0.bind (run row27686Orientation.signs 25 0x76a5a695a965a693a9739573a95395626352769195716371973197409140961096b861a592a3a9739873a2735273a6539043)) = box27686_15_gram352_run32 := by decide +kernel

private theorem box27686_15_gram352_run : box27686_15_gram351_left.bind (run row27686Orientation.signs 57 0x76a5a695a965a693a9739573a95395626352769195716371973197409140961096b861a592a3a9739873a2735273a65390436352605276329871503140318621a94097402130321061a587a375a3a983827352732173a0735073a65391439043635275a182a1a37153714371974170313210) = box27686_15_gram352_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x76a5a695a965a693a9739573a95395626352769195716371973197409140961096b861a592a3a9739873a2735273a65390436352605276329871503140318621a94097402130321061a587a375a3a983827352732173a0735073a65391439043635275a182a1a37153714371974170313210 box27686_15_gram352_run0_eq (box27686_15_gram352_run32_eq)

def box27686_15_gram352 : Tree 12 := .close 57 0x76a5a695a965a693a9739573a95395626352769195716371973197409140961096b861a592a3a9739873a2735273a65390436352605276329871503140318621a94097402130321061a587a375a3a983827352732173a0735073a65391439043635275a182a1a37153714371974170313210
private theorem box27686_15_gram352_checked : box27686_15_gram352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram351_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram352_run (by decide +kernel)

private def box27686_15_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram351_right.bind (run row27686Orientation.signs 32 0x976176219740914021309610321061a576a3a693217390436352605270329741503140316321a94021309610321061a552a3a27352732173a0735073a65391439043607263527632a471a3715371437170313210))).map Grid.toRows)
private def box27686_15_gram353_run0 : Option (Grid 12) := box27686_15_gram353_run0Rows.map Grid.ofRows
private theorem box27686_15_gram353_run0_eq : (box27686_15_gram351_right.bind (run row27686Orientation.signs 32 0x976176219740914021309610321061a576a3a693217390436352605270329741503140316321a94021309610321061a552a3a27352732173a0735073a65391439043607263527632a471a3715371437170313210)) = box27686_15_gram353_run0 := by decide +kernel

private def box27686_15_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram353_run0.bind (run row27686Orientation.signs 10 0x976176219740914021309610321061a576a3a693))).map Grid.toRows)
private def box27686_15_gram353_run32 : Option (Grid 12) := box27686_15_gram353_run32Rows.map Grid.ofRows
private theorem box27686_15_gram353_run32_eq : (box27686_15_gram353_run0.bind (run row27686Orientation.signs 10 0x976176219740914021309610321061a576a3a693)) = box27686_15_gram353_run32 := by decide +kernel

private theorem box27686_15_gram353_run : box27686_15_gram351_right.bind (run row27686Orientation.signs 42 0x976176219740914021309610321061a576a3a693217390436352605270329741503140316321a94021309610321061a552a3a27352732173a0735073a65391439043607263527632a471a3715371437170313210) = box27686_15_gram353_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x976176219740914021309610321061a576a3a693217390436352605270329741503140316321a94021309610321061a552a3a27352732173a0735073a65391439043607263527632a471a3715371437170313210 box27686_15_gram353_run0_eq (box27686_15_gram353_run32_eq)

def box27686_15_gram353 : Tree 12 := .close 42 0x976176219740914021309610321061a576a3a693217390436352605270329741503140316321a94021309610321061a552a3a27352732173a0735073a65391439043607263527632a471a3715371437170313210
private theorem box27686_15_gram353_checked : box27686_15_gram353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram351_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram353_run (by decide +kernel)

def box27686_15_gram351 : Tree 12 := .split 30 0x21303210527321733210a27321736352213032105273217391402130321075a321735371a031403121306320321087a375a3217391436052a3714371 1 7 (-79518198899638) box27686_15_gram352 box27686_15_gram353
private theorem box27686_15_gram351_checked : box27686_15_gram351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram350_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram351_run box27686_15_gram351_left_eq box27686_15_gram351_right_eq box27686_15_gram352_checked box27686_15_gram353_checked

private def box27686_15_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram350_right.bind (run row27686Orientation.signs 21 0x217321303210217321303210217364512130321061a58573217321306320321087a375a321736052a371))).map Grid.toRows)
private def box27686_15_gram354_run0 : Option (Grid 12) := box27686_15_gram354_run0Rows.map Grid.ofRows
private theorem box27686_15_gram354_run0_eq : (box27686_15_gram350_right.bind (run row27686Orientation.signs 21 0x217321303210217321303210217364512130321061a58573217321306320321087a375a321736052a371)) = box27686_15_gram354_run0 := by decide +kernel

private theorem box27686_15_gram354_run : box27686_15_gram350_right.bind (run row27686Orientation.signs 21 0x217321303210217321303210217364512130321061a58573217321306320321087a375a321736052a371) = box27686_15_gram354_run0 :=
  box27686_15_gram354_run0_eq

private def box27686_15_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram354_run0 0 0 1 7 (-79518198899638) false).map Grid.toRows)
private def box27686_15_gram354_left : Option (Grid 12) := box27686_15_gram354_leftRows.map Grid.ofRows
private theorem box27686_15_gram354_left_eq : splitChild? row27686Orientation.signs box27686_15_gram354_run0 0 0 1 7 (-79518198899638) false = box27686_15_gram354_left := by decide +kernel

private def box27686_15_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram354_run0 0 0 1 7 (-79518198899638) true).map Grid.toRows)
private def box27686_15_gram354_right : Option (Grid 12) := box27686_15_gram354_rightRows.map Grid.ofRows
private theorem box27686_15_gram354_right_eq : splitChild? row27686Orientation.signs box27686_15_gram354_run0 0 0 1 7 (-79518198899638) true = box27686_15_gram354_right := by decide +kernel

private def box27686_15_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram354_left.bind (run row27686Orientation.signs 32 0x8741321061a58493a2732173a65363529741a94098409140213032105273217380738091847150314031321087a375a38493a0739853954391435471a371537143717031))).map Grid.toRows)
private def box27686_15_gram355_run0 : Option (Grid 12) := box27686_15_gram355_run0Rows.map Grid.ofRows
private theorem box27686_15_gram355_run0_eq : (box27686_15_gram354_left.bind (run row27686Orientation.signs 32 0x8741321061a58493a2732173a65363529741a94098409140213032105273217380738091847150314031321087a375a38493a0739853954391435471a371537143717031)) = box27686_15_gram355_run0 := by decide +kernel

private def box27686_15_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram355_run0.bind (run row27686Orientation.signs 2 0x87413210))).map Grid.toRows)
private def box27686_15_gram355_run32 : Option (Grid 12) := box27686_15_gram355_run32Rows.map Grid.ofRows
private theorem box27686_15_gram355_run32_eq : (box27686_15_gram355_run0.bind (run row27686Orientation.signs 2 0x87413210)) = box27686_15_gram355_run32 := by decide +kernel

private theorem box27686_15_gram355_run : box27686_15_gram354_left.bind (run row27686Orientation.signs 34 0x8741321061a58493a2732173a65363529741a94098409140213032105273217380738091847150314031321087a375a38493a0739853954391435471a371537143717031) = box27686_15_gram355_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x8741321061a58493a2732173a65363529741a94098409140213032105273217380738091847150314031321087a375a38493a0739853954391435471a371537143717031 box27686_15_gram355_run0_eq (box27686_15_gram355_run32_eq)

private def box27686_15_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram355_run32 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram355_left : Option (Grid 12) := box27686_15_gram355_leftRows.map Grid.ofRows
private theorem box27686_15_gram355_left_eq : splitChild? row27686Orientation.signs box27686_15_gram355_run32 0 0 1 10 (148913746987458) false = box27686_15_gram355_left := by decide +kernel

private def box27686_15_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram355_run32 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram355_right : Option (Grid 12) := box27686_15_gram355_rightRows.map Grid.ofRows
private theorem box27686_15_gram355_right_eq : splitChild? row27686Orientation.signs box27686_15_gram355_run32 0 0 1 10 (148913746987458) true = box27686_15_gram355_right := by decide +kernel

private def box27686_15_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram355_left.bind (run row27686Orientation.signs 21 0x961090a397419731a940914090a3a940a051504161a560525471a0415041a62161a5527375a1a471a621))).map Grid.toRows)
private def box27686_15_gram356_run0 : Option (Grid 12) := box27686_15_gram356_run0Rows.map Grid.ofRows
private theorem box27686_15_gram356_run0_eq : (box27686_15_gram355_left.bind (run row27686Orientation.signs 21 0x961090a397419731a940914090a3a940a051504161a560525471a0415041a62161a5527375a1a471a621)) = box27686_15_gram356_run0 := by decide +kernel

private theorem box27686_15_gram356_run : box27686_15_gram355_left.bind (run row27686Orientation.signs 21 0x961090a397419731a940914090a3a940a051504161a560525471a0415041a62161a5527375a1a471a621) = box27686_15_gram356_run0 :=
  box27686_15_gram356_run0_eq

private def box27686_15_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram356_run0 0 0 3 7 (-14362437174495) false).map Grid.toRows)
private def box27686_15_gram356_left : Option (Grid 12) := box27686_15_gram356_leftRows.map Grid.ofRows
private theorem box27686_15_gram356_left_eq : splitChild? row27686Orientation.signs box27686_15_gram356_run0 0 0 3 7 (-14362437174495) false = box27686_15_gram356_left := by decide +kernel

private def box27686_15_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram356_run0 0 0 3 7 (-14362437174495) true).map Grid.toRows)
private def box27686_15_gram356_right : Option (Grid 12) := box27686_15_gram356_rightRows.map Grid.ofRows
private theorem box27686_15_gram356_right_eq : splitChild? row27686Orientation.signs box27686_15_gram356_run0 0 0 3 7 (-14362437174495) true = box27686_15_gram356_right := by decide +kernel

private def box27686_15_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram356_left.bind (run row27686Orientation.signs 32 0x86919681986186216190914086b996b898b661a5908398738273817380414031a6218621974021309610321086b987a39873a2738273217391439043a371437197317031))).map Grid.toRows)
private def box27686_15_gram357_run0 : Option (Grid 12) := box27686_15_gram357_run0Rows.map Grid.ofRows
private theorem box27686_15_gram357_run0_eq : (box27686_15_gram356_left.bind (run row27686Orientation.signs 32 0x86919681986186216190914086b996b898b661a5908398738273817380414031a6218621974021309610321086b987a39873a2738273217391439043a371437197317031)) = box27686_15_gram357_run0 := by decide +kernel

private def box27686_15_gram357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram357_run0.bind (run row27686Orientation.signs 2 0x86919681))).map Grid.toRows)
private def box27686_15_gram357_run32 : Option (Grid 12) := box27686_15_gram357_run32Rows.map Grid.ofRows
private theorem box27686_15_gram357_run32_eq : (box27686_15_gram357_run0.bind (run row27686Orientation.signs 2 0x86919681)) = box27686_15_gram357_run32 := by decide +kernel

private theorem box27686_15_gram357_run : box27686_15_gram356_left.bind (run row27686Orientation.signs 34 0x86919681986186216190914086b996b898b661a5908398738273817380414031a6218621974021309610321086b987a39873a2738273217391439043a371437197317031) = box27686_15_gram357_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x86919681986186216190914086b996b898b661a5908398738273817380414031a6218621974021309610321086b987a39873a2738273217391439043a371437197317031 box27686_15_gram357_run0_eq (box27686_15_gram357_run32_eq)

def box27686_15_gram357 : Tree 12 := .close 34 0x86919681986186216190914086b996b898b661a5908398738273817380414031a6218621974021309610321086b987a39873a2738273217391439043a371437197317031
private theorem box27686_15_gram357_checked : box27686_15_gram357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram356_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram357_run (by decide +kernel)

private def box27686_15_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram356_right.bind (run row27686Orientation.signs 32 0x869196819861862161909140961086b996b898b661a5908398738273817321738073605282618041a621862197409610321086b987a390a39873a2738273527381732173a3717031))).map Grid.toRows)
private def box27686_15_gram358_run0 : Option (Grid 12) := box27686_15_gram358_run0Rows.map Grid.ofRows
private theorem box27686_15_gram358_run0_eq : (box27686_15_gram356_right.bind (run row27686Orientation.signs 32 0x869196819861862161909140961086b996b898b661a5908398738273817321738073605282618041a621862197409610321086b987a390a39873a2738273527381732173a3717031)) = box27686_15_gram358_run0 := by decide +kernel

private def box27686_15_gram358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram358_run0.bind (run row27686Orientation.signs 4 0x8691968198618621))).map Grid.toRows)
private def box27686_15_gram358_run32 : Option (Grid 12) := box27686_15_gram358_run32Rows.map Grid.ofRows
private theorem box27686_15_gram358_run32_eq : (box27686_15_gram358_run0.bind (run row27686Orientation.signs 4 0x8691968198618621)) = box27686_15_gram358_run32 := by decide +kernel

private theorem box27686_15_gram358_run : box27686_15_gram356_right.bind (run row27686Orientation.signs 36 0x869196819861862161909140961086b996b898b661a5908398738273817321738073605282618041a621862197409610321086b987a390a39873a2738273527381732173a3717031) = box27686_15_gram358_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x869196819861862161909140961086b996b898b661a5908398738273817321738073605282618041a621862197409610321086b987a390a39873a2738273527381732173a3717031 box27686_15_gram358_run0_eq (box27686_15_gram358_run32_eq)

def box27686_15_gram358 : Tree 12 := .close 36 0x869196819861862161909140961086b996b898b661a5908398738273817321738073605282618041a621862197409610321086b987a390a39873a2738273527381732173a3717031
private theorem box27686_15_gram358_checked : box27686_15_gram358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram356_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram358_run (by decide +kernel)

def box27686_15_gram356 : Tree 12 := .split 21 0x961090a397419731a940914090a3a940a051504161a560525471a0415041a62161a5527375a1a471a621 3 7 (-14362437174495) box27686_15_gram357 box27686_15_gram358
private theorem box27686_15_gram356_checked : box27686_15_gram356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram355_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram356_run box27686_15_gram356_left_eq box27686_15_gram356_right_eq box27686_15_gram357_checked box27686_15_gram358_checked

private def box27686_15_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram355_right.bind (run row27686Orientation.signs 32 0x529696a5a693a95395626352637132a0961061a5a67592a390a39573a2735273a653635260525041a03132a0a940974090a3a983a273527375a1a471a371a031))).map Grid.toRows)
private def box27686_15_gram359_run0 : Option (Grid 12) := box27686_15_gram359_run0Rows.map Grid.ofRows
private theorem box27686_15_gram359_run0_eq : (box27686_15_gram355_right.bind (run row27686Orientation.signs 32 0x529696a5a693a95395626352637132a0961061a5a67592a390a39573a2735273a653635260525041a03132a0a940974090a3a983a273527375a1a471a371a031)) = box27686_15_gram359_run0 := by decide +kernel

private theorem box27686_15_gram359_run : box27686_15_gram355_right.bind (run row27686Orientation.signs 32 0x529696a5a693a95395626352637132a0961061a5a67592a390a39573a2735273a653635260525041a03132a0a940974090a3a983a273527375a1a471a371a031) = box27686_15_gram359_run0 :=
  box27686_15_gram359_run0_eq

def box27686_15_gram359 : Tree 12 := .close 32 0x529696a5a693a95395626352637132a0961061a5a67592a390a39573a2735273a653635260525041a03132a0a940974090a3a983a273527375a1a471a371a031
private theorem box27686_15_gram359_checked : box27686_15_gram359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram355_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram359_run (by decide +kernel)

def box27686_15_gram355 : Tree 12 := .split 34 0x8741321061a58493a2732173a65363529741a94098409140213032105273217380738091847150314031321087a375a38493a0739853954391435471a371537143717031 1 10 (148913746987458) box27686_15_gram356 box27686_15_gram359
private theorem box27686_15_gram355_checked : box27686_15_gram355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram354_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram355_run box27686_15_gram355_left_eq box27686_15_gram355_right_eq box27686_15_gram356_checked box27686_15_gram359_checked

private def box27686_15_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram354_right.bind (run row27686Orientation.signs 32 0x64316490961063b996b8b39898b661a590a3a693a9536492637260729562635260524231862176216450a940984021309610321086b961a592a390a380a38493a273827352732173a6536352605282a1a0515041a940984021309610321061a584935273217380739853a65376539543635260527032847154715041a031503140312130321087a375a352a385738473a27352732173a073914387a1a4715471a37153714371703121303210))).map Grid.toRows)
private def box27686_15_gram360_run0 : Option (Grid 12) := box27686_15_gram360_run0Rows.map Grid.ofRows
private theorem box27686_15_gram360_run0_eq : (box27686_15_gram354_right.bind (run row27686Orientation.signs 32 0x64316490961063b996b8b39898b661a590a3a693a9536492637260729562635260524231862176216450a940984021309610321086b961a592a390a380a38493a273827352732173a6536352605282a1a0515041a940984021309610321061a584935273217380739853a65376539543635260527032847154715041a031503140312130321087a375a352a385738473a27352732173a073914387a1a4715471a37153714371703121303210)) = box27686_15_gram360_run0 := by decide +kernel

private def box27686_15_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram360_run0.bind (run row27686Orientation.signs 32 0x64316490961063b996b8b39898b661a590a3a693a9536492637260729562635260524231862176216450a940984021309610321086b961a592a390a380a38493a273827352732173a6536352605282a1a0515041a940984021309610321061a584935273217380739853a653))).map Grid.toRows)
private def box27686_15_gram360_run32 : Option (Grid 12) := box27686_15_gram360_run32Rows.map Grid.ofRows
private theorem box27686_15_gram360_run32_eq : (box27686_15_gram360_run0.bind (run row27686Orientation.signs 32 0x64316490961063b996b8b39898b661a590a3a693a9536492637260729562635260524231862176216450a940984021309610321086b961a592a390a380a38493a273827352732173a6536352605282a1a0515041a940984021309610321061a584935273217380739853a653)) = box27686_15_gram360_run32 := by decide +kernel

private def box27686_15_gram360_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram360_run32.bind (run row27686Orientation.signs 22 0x64316490961063b996b8b39898b661a590a3a693a9536492637260729562635260524231862176216450a940))).map Grid.toRows)
private def box27686_15_gram360_run64 : Option (Grid 12) := box27686_15_gram360_run64Rows.map Grid.ofRows
private theorem box27686_15_gram360_run64_eq : (box27686_15_gram360_run32.bind (run row27686Orientation.signs 22 0x64316490961063b996b8b39898b661a590a3a693a9536492637260729562635260524231862176216450a940)) = box27686_15_gram360_run64 := by decide +kernel

private theorem box27686_15_gram360_run : box27686_15_gram354_right.bind (run row27686Orientation.signs 86 0x64316490961063b996b8b39898b661a590a3a693a9536492637260729562635260524231862176216450a940984021309610321086b961a592a390a380a38493a273827352732173a6536352605282a1a0515041a940984021309610321061a584935273217380739853a65376539543635260527032847154715041a031503140312130321087a375a352a385738473a27352732173a073914387a1a4715471a37153714371703121303210) = box27686_15_gram360_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x64316490961063b996b8b39898b661a590a3a693a9536492637260729562635260524231862176216450a940984021309610321086b961a592a390a380a38493a273827352732173a6536352605282a1a0515041a940984021309610321061a584935273217380739853a65376539543635260527032847154715041a031503140312130321087a375a352a385738473a27352732173a073914387a1a4715471a37153714371703121303210 box27686_15_gram360_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x64316490961063b996b8b39898b661a590a3a693a9536492637260729562635260524231862176216450a940984021309610321086b961a592a390a380a38493a273827352732173a6536352605282a1a0515041a940984021309610321061a584935273217380739853a653 box27686_15_gram360_run32_eq (box27686_15_gram360_run64_eq))

def box27686_15_gram360 : Tree 12 := .close 86 0x64316490961063b996b8b39898b661a590a3a693a9536492637260729562635260524231862176216450a940984021309610321086b961a592a390a380a38493a273827352732173a6536352605282a1a0515041a940984021309610321061a584935273217380739853a65376539543635260527032847154715041a031503140312130321087a375a352a385738473a27352732173a073914387a1a4715471a37153714371703121303210
private theorem box27686_15_gram360_checked : box27686_15_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram354_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram360_run (by decide +kernel)

def box27686_15_gram354 : Tree 12 := .split 21 0x217321303210217321303210217364512130321061a58573217321306320321087a375a321736052a371 1 7 (-79518198899638) box27686_15_gram355 box27686_15_gram360
private theorem box27686_15_gram354_checked : box27686_15_gram354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram350_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram354_run box27686_15_gram354_left_eq box27686_15_gram354_right_eq box27686_15_gram355_checked box27686_15_gram360_checked

def box27686_15_gram350 : Tree 12 := .split 12 0x527332102173504150312130321053712130217387a175a1 3 7 (-20338269811481) box27686_15_gram351 box27686_15_gram354
theorem box27686_15_gram350_checked : box27686_15_gram350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram336_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram350_run box27686_15_gram350_left_eq box27686_15_gram350_right_eq box27686_15_gram351_checked box27686_15_gram354_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
