module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1382_right.bind (run row27686Orientation.signs 4 0x9230213032102173))).map Grid.toRows)
private def box27686_21_gram1394_run0 : Option (Grid 12) := box27686_21_gram1394_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1394_run0_eq : (box27686_21_gram1382_right.bind (run row27686Orientation.signs 4 0x9230213032102173)) = box27686_21_gram1394_run0 := by decide +kernel

private theorem box27686_21_gram1394_run : box27686_21_gram1382_right.bind (run row27686Orientation.signs 4 0x9230213032102173) = box27686_21_gram1394_run0 :=
  box27686_21_gram1394_run0_eq

private def box27686_21_gram1394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1394_run0 0 0 1 7 (-59244553927813) false).map Grid.toRows)
private def box27686_21_gram1394_left : Option (Grid 12) := box27686_21_gram1394_leftRows.map Grid.ofRows
private theorem box27686_21_gram1394_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1394_run0 0 0 1 7 (-59244553927813) false = box27686_21_gram1394_left := by decide +kernel

private def box27686_21_gram1394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1394_run0 0 0 1 7 (-59244553927813) true).map Grid.toRows)
private def box27686_21_gram1394_right : Option (Grid 12) := box27686_21_gram1394_rightRows.map Grid.ofRows
private theorem box27686_21_gram1394_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1394_run0 0 0 1 7 (-59244553927813) true = box27686_21_gram1394_right := by decide +kernel

private def box27686_21_gram1395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1394_left.bind (run row27686Orientation.signs 23 0x84935031984084308493217380739853954363728571547153714031327087a3914375a1a471a371637143717031))).map Grid.toRows)
private def box27686_21_gram1395_run0 : Option (Grid 12) := box27686_21_gram1395_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1395_run0_eq : (box27686_21_gram1394_left.bind (run row27686Orientation.signs 23 0x84935031984084308493217380739853954363728571547153714031327087a3914375a1a471a371637143717031)) = box27686_21_gram1395_run0 := by decide +kernel

private theorem box27686_21_gram1395_run : box27686_21_gram1394_left.bind (run row27686Orientation.signs 23 0x84935031984084308493217380739853954363728571547153714031327087a3914375a1a471a371637143717031) = box27686_21_gram1395_run0 :=
  box27686_21_gram1395_run0_eq

private def box27686_21_gram1395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1395_run0 0 0 1 10 (127608652450449) false).map Grid.toRows)
private def box27686_21_gram1395_left : Option (Grid 12) := box27686_21_gram1395_leftRows.map Grid.ofRows
private theorem box27686_21_gram1395_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1395_run0 0 0 1 10 (127608652450449) false = box27686_21_gram1395_left := by decide +kernel

private def box27686_21_gram1395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1395_run0 0 0 1 10 (127608652450449) true).map Grid.toRows)
private def box27686_21_gram1395_right : Option (Grid 12) := box27686_21_gram1395_rightRows.map Grid.ofRows
private theorem box27686_21_gram1395_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1395_run0 0 0 1 10 (127608652450449) true = box27686_21_gram1395_right := by decide +kernel

private def box27686_21_gram1396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1395_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a5a693967197418621762186b996b861a598a38193769263529671a6218621a940914096b861a598a390a3a27382735273817321737692967197418741a62192a03270a9409840914096b861a592a390a39783a27381732173a073a653765363528471a051705187415041503186213270a940984061a587a38493a983827352738173a0738073a65363528471547153717051a3415041984084a787a380a35273a073807387a175a154a1a471a371a341))).map Grid.toRows)
private def box27686_21_gram1396_run0 : Option (Grid 12) := box27686_21_gram1396_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1396_run0_eq : (box27686_21_gram1395_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a5a693967197418621762186b996b861a598a38193769263529671a6218621a940914096b861a598a390a3a27382735273817321737692967197418741a62192a03270a9409840914096b861a592a390a39783a27381732173a073a653765363528471a051705187415041503186213270a940984061a587a38493a983827352738173a0738073a65363528471547153717051a3415041984084a787a380a35273a073807387a175a154a1a471a371a341)) = box27686_21_gram1396_run0 := by decide +kernel

private def box27686_21_gram1396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1396_run0.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a5a693967197418621762186b996b861a598a38193769263529671a6218621a940914096b861a598a390a3a27382735273817321737692967197418741a62192a03270a9409840914096b861a592a390a39783a27381732173a073a653765363528471a051705187415041503186213270))).map Grid.toRows)
private def box27686_21_gram1396_run32 : Option (Grid 12) := box27686_21_gram1396_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1396_run32_eq : (box27686_21_gram1396_run0.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a5a693967197418621762186b996b861a598a38193769263529671a6218621a940914096b861a598a390a3a27382735273817321737692967197418741a62192a03270a9409840914096b861a592a390a39783a27381732173a073a653765363528471a051705187415041503186213270)) = box27686_21_gram1396_run32 := by decide +kernel

private def box27686_21_gram1396_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1396_run32.bind (run row27686Orientation.signs 30 0x8162826186b996b898b661a5a693967197418621762186b996b861a598a38193769263529671a6218621a940914096b861a598a390a3a27382735273))).map Grid.toRows)
private def box27686_21_gram1396_run64 : Option (Grid 12) := box27686_21_gram1396_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1396_run64_eq : (box27686_21_gram1396_run32.bind (run row27686Orientation.signs 30 0x8162826186b996b898b661a5a693967197418621762186b996b861a598a38193769263529671a6218621a940914096b861a598a390a3a27382735273)) = box27686_21_gram1396_run64 := by decide +kernel

private theorem box27686_21_gram1396_run : box27686_21_gram1395_left.bind (run row27686Orientation.signs 94 0x8162826186b996b898b661a5a693967197418621762186b996b861a598a38193769263529671a6218621a940914096b861a598a390a3a27382735273817321737692967197418741a62192a03270a9409840914096b861a592a390a39783a27381732173a073a653765363528471a051705187415041503186213270a940984061a587a38493a983827352738173a0738073a65363528471547153717051a3415041984084a787a380a35273a073807387a175a154a1a471a371a341) = box27686_21_gram1396_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0x8162826186b996b898b661a5a693967197418621762186b996b861a598a38193769263529671a6218621a940914096b861a598a390a3a27382735273817321737692967197418741a62192a03270a9409840914096b861a592a390a39783a27381732173a073a653765363528471a051705187415041503186213270a940984061a587a38493a983827352738173a0738073a65363528471547153717051a3415041984084a787a380a35273a073807387a175a154a1a471a371a341 box27686_21_gram1396_run0_eq (run_from_eq row27686Orientation.signs 32 30 0x8162826186b996b898b661a5a693967197418621762186b996b861a598a38193769263529671a6218621a940914096b861a598a390a3a27382735273817321737692967197418741a62192a03270a9409840914096b861a592a390a39783a27381732173a073a653765363528471a051705187415041503186213270 box27686_21_gram1396_run32_eq (box27686_21_gram1396_run64_eq))

def box27686_21_gram1396 : Tree 12 := .close 94 0x8162826186b996b898b661a5a693967197418621762186b996b861a598a38193769263529671a6218621a940914096b861a598a390a3a27382735273817321737692967197418741a62192a03270a9409840914096b861a592a390a39783a27381732173a073a653765363528471a051705187415041503186213270a940984061a587a38493a983827352738173a0738073a65363528471547153717051a3415041984084a787a380a35273a073807387a175a154a1a471a371a341
private theorem box27686_21_gram1396_checked : box27686_21_gram1396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1395_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1396_run (by decide +kernel)

private def box27686_21_gram1397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1395_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a621984061a521738073847170515031a6213270a94061a587a3a983a273a65363525371a0517051a3415041984084a787a3527387a175a1a471a341))).map Grid.toRows)
private def box27686_21_gram1397_run0 : Option (Grid 12) := box27686_21_gram1397_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1397_run0_eq : (box27686_21_gram1395_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a621984061a521738073847170515031a6213270a94061a587a3a983a273a65363525371a0517051a3415041984084a787a3527387a175a1a471a341)) = box27686_21_gram1397_run0 := by decide +kernel

private def box27686_21_gram1397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1397_run0.bind (run row27686Orientation.signs 5 0x61a5a62161a5a62161a5))).map Grid.toRows)
private def box27686_21_gram1397_run32 : Option (Grid 12) := box27686_21_gram1397_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1397_run32_eq : (box27686_21_gram1397_run0.bind (run row27686Orientation.signs 5 0x61a5a62161a5a62161a5)) = box27686_21_gram1397_run32 := by decide +kernel

private theorem box27686_21_gram1397_run : box27686_21_gram1395_right.bind (run row27686Orientation.signs 37 0x61a5a62161a5a62161a5a62161a5a621984061a521738073847170515031a6213270a94061a587a3a983a273a65363525371a0517051a3415041984084a787a3527387a175a1a471a341) = box27686_21_gram1397_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x61a5a62161a5a62161a5a62161a5a621984061a521738073847170515031a6213270a94061a587a3a983a273a65363525371a0517051a3415041984084a787a3527387a175a1a471a341 box27686_21_gram1397_run0_eq (box27686_21_gram1397_run32_eq)

private def box27686_21_gram1397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1397_run32 0 0 3 7 (35802648702368) false).map Grid.toRows)
private def box27686_21_gram1397_left : Option (Grid 12) := box27686_21_gram1397_leftRows.map Grid.ofRows
private theorem box27686_21_gram1397_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1397_run32 0 0 3 7 (35802648702368) false = box27686_21_gram1397_left := by decide +kernel

private def box27686_21_gram1397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1397_run32 0 0 3 7 (35802648702368) true).map Grid.toRows)
private def box27686_21_gram1397_right : Option (Grid 12) := box27686_21_gram1397_rightRows.map Grid.ofRows
private theorem box27686_21_gram1397_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1397_run32 0 0 3 7 (35802648702368) true = box27686_21_gram1397_right := by decide +kernel

private def box27686_21_gram1398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1397_left.bind (run row27686Orientation.signs 32 0x98b696719731862176219840914086b996b861a590a39873827381732173807387a182a196718471a051a341973150314031a621862176213270a9409840914061a587a390a38493a983a273827381732173a0735073914376a2a371537143717031a6213270))).map Grid.toRows)
private def box27686_21_gram1398_run0 : Option (Grid 12) := box27686_21_gram1398_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1398_run0_eq : (box27686_21_gram1397_left.bind (run row27686Orientation.signs 32 0x98b696719731862176219840914086b996b861a590a39873827381732173807387a182a196718471a051a341973150314031a621862176213270a9409840914061a587a390a38493a983a273827381732173a0735073914376a2a371537143717031a6213270)) = box27686_21_gram1398_run0 := by decide +kernel

private def box27686_21_gram1398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1398_run0.bind (run row27686Orientation.signs 19 0x98b696719731862176219840914086b996b861a590a39873827381732173807387a182a19671))).map Grid.toRows)
private def box27686_21_gram1398_run32 : Option (Grid 12) := box27686_21_gram1398_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1398_run32_eq : (box27686_21_gram1398_run0.bind (run row27686Orientation.signs 19 0x98b696719731862176219840914086b996b861a590a39873827381732173807387a182a19671)) = box27686_21_gram1398_run32 := by decide +kernel

private theorem box27686_21_gram1398_run : box27686_21_gram1397_left.bind (run row27686Orientation.signs 51 0x98b696719731862176219840914086b996b861a590a39873827381732173807387a182a196718471a051a341973150314031a621862176213270a9409840914061a587a390a38493a983a273827381732173a0735073914376a2a371537143717031a6213270) = box27686_21_gram1398_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x98b696719731862176219840914086b996b861a590a39873827381732173807387a182a196718471a051a341973150314031a621862176213270a9409840914061a587a390a38493a983a273827381732173a0735073914376a2a371537143717031a6213270 box27686_21_gram1398_run0_eq (box27686_21_gram1398_run32_eq)

def box27686_21_gram1398 : Tree 12 := .close 51 0x98b696719731862176219840914086b996b861a590a39873827381732173807387a182a196718471a051a341973150314031a621862176213270a9409840914061a587a390a38493a983a273827381732173a0735073914376a2a371537143717031a6213270
private theorem box27686_21_gram1398_checked : box27686_21_gram1398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1397_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1398_run (by decide +kernel)

private def box27686_21_gram1399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1397_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a59873827396719731a6218621762132709840914061a587a382a38493a273827381732173914376a2a37143717031a6213270))).map Grid.toRows)
private def box27686_21_gram1399_run0 : Option (Grid 12) := box27686_21_gram1399_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1399_run0_eq : (box27686_21_gram1397_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a59873827396719731a6218621762132709840914061a587a382a38493a273827381732173914376a2a37143717031a6213270)) = box27686_21_gram1399_run0 := by decide +kernel

private theorem box27686_21_gram1399_run : box27686_21_gram1397_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a59873827396719731a6218621762132709840914061a587a382a38493a273827381732173914376a2a37143717031a6213270) = box27686_21_gram1399_run0 :=
  box27686_21_gram1399_run0_eq

def box27686_21_gram1399 : Tree 12 := .close 32 0x81628132826186b996b898b661a59873827396719731a6218621762132709840914061a587a382a38493a273827381732173914376a2a37143717031a6213270
private theorem box27686_21_gram1399_checked : box27686_21_gram1399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1397_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1399_run (by decide +kernel)

def box27686_21_gram1397 : Tree 12 := .split 37 0x61a5a62161a5a62161a5a62161a5a621984061a521738073847170515031a6213270a94061a587a3a983a273a65363525371a0517051a3415041984084a787a3527387a175a1a471a341 3 7 (35802648702368) box27686_21_gram1398 box27686_21_gram1399
private theorem box27686_21_gram1397_checked : box27686_21_gram1397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1395_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1397_run box27686_21_gram1397_left_eq box27686_21_gram1397_right_eq box27686_21_gram1398_checked box27686_21_gram1399_checked

def box27686_21_gram1395 : Tree 12 := .split 23 0x84935031984084308493217380739853954363728571547153714031327087a3914375a1a471a371637143717031 1 10 (127608652450449) box27686_21_gram1396 box27686_21_gram1397
private theorem box27686_21_gram1395_checked : box27686_21_gram1395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1394_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1395_run box27686_21_gram1395_left_eq box27686_21_gram1395_right_eq box27686_21_gram1396_checked box27686_21_gram1397_checked

private def box27686_21_gram1400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1394_right.bind (run row27686Orientation.signs 32 0x61a52173a62161a5a273a621321061a52173a621321061a5a2732173a621321061a5a2732173765332102173a6536352321052732173973191402130321021735371403121306320321021739143607275a1a3714371703121303210))).map Grid.toRows)
private def box27686_21_gram1400_run0 : Option (Grid 12) := box27686_21_gram1400_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1400_run0_eq : (box27686_21_gram1394_right.bind (run row27686Orientation.signs 32 0x61a52173a62161a5a273a621321061a52173a621321061a5a2732173a621321061a5a2732173765332102173a6536352321052732173973191402130321021735371403121306320321021739143607275a1a3714371703121303210)) = box27686_21_gram1400_run0 := by decide +kernel

private def box27686_21_gram1400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1400_run0.bind (run row27686Orientation.signs 14 0x61a52173a62161a5a273a621321061a52173a621321061a5a2732173))).map Grid.toRows)
private def box27686_21_gram1400_run32 : Option (Grid 12) := box27686_21_gram1400_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1400_run32_eq : (box27686_21_gram1400_run0.bind (run row27686Orientation.signs 14 0x61a52173a62161a5a273a621321061a52173a621321061a5a2732173)) = box27686_21_gram1400_run32 := by decide +kernel

private theorem box27686_21_gram1400_run : box27686_21_gram1394_right.bind (run row27686Orientation.signs 46 0x61a52173a62161a5a273a621321061a52173a621321061a5a2732173a621321061a5a2732173765332102173a6536352321052732173973191402130321021735371403121306320321021739143607275a1a3714371703121303210) = box27686_21_gram1400_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x61a52173a62161a5a273a621321061a52173a621321061a5a2732173a621321061a5a2732173765332102173a6536352321052732173973191402130321021735371403121306320321021739143607275a1a3714371703121303210 box27686_21_gram1400_run0_eq (box27686_21_gram1400_run32_eq)

private def box27686_21_gram1400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1400_run32 0 0 1 10 (127608652450449) false).map Grid.toRows)
private def box27686_21_gram1400_left : Option (Grid 12) := box27686_21_gram1400_leftRows.map Grid.ofRows
private theorem box27686_21_gram1400_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1400_run32 0 0 1 10 (127608652450449) false = box27686_21_gram1400_left := by decide +kernel

private def box27686_21_gram1400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1400_run32 0 0 1 10 (127608652450449) true).map Grid.toRows)
private def box27686_21_gram1400_right : Option (Grid 12) := box27686_21_gram1400_rightRows.map Grid.ofRows
private theorem box27686_21_gram1400_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1400_run32 0 0 1 10 (127608652450449) true = box27686_21_gram1400_right := by decide +kernel

private def box27686_21_gram1401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1400_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b6817387a1967186217621984061a582a38493827381732173807382a1a6219840321084a761a587a380a3a2732173a07387a1a471a371a6213210))).map Grid.toRows)
private def box27686_21_gram1401_run0 : Option (Grid 12) := box27686_21_gram1401_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1401_run0_eq : (box27686_21_gram1400_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b6817387a1967186217621984061a582a38493827381732173807382a1a6219840321084a761a587a380a3a2732173a07387a1a471a371a6213210)) = box27686_21_gram1401_run0 := by decide +kernel

private def box27686_21_gram1401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1401_run0.bind (run row27686Orientation.signs 2 0x81628261))).map Grid.toRows)
private def box27686_21_gram1401_run32 : Option (Grid 12) := box27686_21_gram1401_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1401_run32_eq : (box27686_21_gram1401_run0.bind (run row27686Orientation.signs 2 0x81628261)) = box27686_21_gram1401_run32 := by decide +kernel

private theorem box27686_21_gram1401_run : box27686_21_gram1400_left.bind (run row27686Orientation.signs 34 0x8162826186b996b898b6817387a1967186217621984061a582a38493827381732173807382a1a6219840321084a761a587a380a3a2732173a07387a1a471a371a6213210) = box27686_21_gram1401_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x8162826186b996b898b6817387a1967186217621984061a582a38493827381732173807382a1a6219840321084a761a587a380a3a2732173a07387a1a471a371a6213210 box27686_21_gram1401_run0_eq (box27686_21_gram1401_run32_eq)

def box27686_21_gram1401 : Tree 12 := .close 34 0x8162826186b996b898b6817387a1967186217621984061a582a38493827381732173807382a1a6219840321084a761a587a380a3a2732173a07387a1a471a371a6213210
private theorem box27686_21_gram1401_checked : box27686_21_gram1401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1400_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1401_run (by decide +kernel)

private def box27686_21_gram1402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1400_right.bind (run row27686Orientation.signs 8 0x61a5a62161a5a27387a1a471a371a621))).map Grid.toRows)
private def box27686_21_gram1402_run0 : Option (Grid 12) := box27686_21_gram1402_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1402_run0_eq : (box27686_21_gram1400_right.bind (run row27686Orientation.signs 8 0x61a5a62161a5a27387a1a471a371a621)) = box27686_21_gram1402_run0 := by decide +kernel

private theorem box27686_21_gram1402_run : box27686_21_gram1400_right.bind (run row27686Orientation.signs 8 0x61a5a62161a5a27387a1a471a371a621) = box27686_21_gram1402_run0 :=
  box27686_21_gram1402_run0_eq

private def box27686_21_gram1402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1402_run0 0 0 3 7 (35802648702368) false).map Grid.toRows)
private def box27686_21_gram1402_left : Option (Grid 12) := box27686_21_gram1402_leftRows.map Grid.ofRows
private theorem box27686_21_gram1402_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1402_run0 0 0 3 7 (35802648702368) false = box27686_21_gram1402_left := by decide +kernel

private def box27686_21_gram1402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1402_run0 0 0 3 7 (35802648702368) true).map Grid.toRows)
private def box27686_21_gram1402_right : Option (Grid 12) := box27686_21_gram1402_rightRows.map Grid.ofRows
private theorem box27686_21_gram1402_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1402_run0 0 0 3 7 (35802648702368) true = box27686_21_gram1402_right := by decide +kernel

private def box27686_21_gram1403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1402_left.bind (run row27686Orientation.signs 32 0x86b996b898b696719731862176219840914086b961a582a3a2738273817321738073914382a1967197314031a621762198402130321084a743a787a380a3a2732173a073807391439043a37143717031))).map Grid.toRows)
private def box27686_21_gram1403_run0 : Option (Grid 12) := box27686_21_gram1403_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1403_run0_eq : (box27686_21_gram1402_left.bind (run row27686Orientation.signs 32 0x86b996b898b696719731862176219840914086b961a582a3a2738273817321738073914382a1967197314031a621762198402130321084a743a787a380a3a2732173a073807391439043a37143717031)) = box27686_21_gram1403_run0 := by decide +kernel

private def box27686_21_gram1403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1403_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696719731862176219840))).map Grid.toRows)
private def box27686_21_gram1403_run32 : Option (Grid 12) := box27686_21_gram1403_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1403_run32_eq : (box27686_21_gram1403_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696719731862176219840)) = box27686_21_gram1403_run32 := by decide +kernel

private theorem box27686_21_gram1403_run : box27686_21_gram1402_left.bind (run row27686Orientation.signs 40 0x86b996b898b696719731862176219840914086b961a582a3a2738273817321738073914382a1967197314031a621762198402130321084a743a787a380a3a2732173a073807391439043a37143717031) = box27686_21_gram1403_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b696719731862176219840914086b961a582a3a2738273817321738073914382a1967197314031a621762198402130321084a743a787a380a3a2732173a073807391439043a37143717031 box27686_21_gram1403_run0_eq (box27686_21_gram1403_run32_eq)

def box27686_21_gram1403 : Tree 12 := .close 40 0x86b996b898b696719731862176219840914086b961a582a3a2738273817321738073914382a1967197314031a621762198402130321084a743a787a380a3a2732173a073807391439043a37143717031
private theorem box27686_21_gram1403_checked : box27686_21_gram1403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1402_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1403_run (by decide +kernel)

private def box27686_21_gram1404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1402_right.bind (run row27686Orientation.signs 31 0x96b898b696719731862176219840914086b961a582738173217380739143967197314031a62176219840321084a743a787a380a3a2732173a0738073a371))).map Grid.toRows)
private def box27686_21_gram1404_run0 : Option (Grid 12) := box27686_21_gram1404_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1404_run0_eq : (box27686_21_gram1402_right.bind (run row27686Orientation.signs 31 0x96b898b696719731862176219840914086b961a582738173217380739143967197314031a62176219840321084a743a787a380a3a2732173a0738073a371)) = box27686_21_gram1404_run0 := by decide +kernel

private theorem box27686_21_gram1404_run : box27686_21_gram1402_right.bind (run row27686Orientation.signs 31 0x96b898b696719731862176219840914086b961a582738173217380739143967197314031a62176219840321084a743a787a380a3a2732173a0738073a371) = box27686_21_gram1404_run0 :=
  box27686_21_gram1404_run0_eq

def box27686_21_gram1404 : Tree 12 := .close 31 0x96b898b696719731862176219840914086b961a582738173217380739143967197314031a62176219840321084a743a787a380a3a2732173a0738073a371
private theorem box27686_21_gram1404_checked : box27686_21_gram1404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1402_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1404_run (by decide +kernel)

def box27686_21_gram1402 : Tree 12 := .split 8 0x61a5a62161a5a27387a1a471a371a621 3 7 (35802648702368) box27686_21_gram1403 box27686_21_gram1404
private theorem box27686_21_gram1402_checked : box27686_21_gram1402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1400_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1402_run box27686_21_gram1402_left_eq box27686_21_gram1402_right_eq box27686_21_gram1403_checked box27686_21_gram1404_checked

def box27686_21_gram1400 : Tree 12 := .split 46 0x61a52173a62161a5a273a621321061a52173a621321061a5a2732173a621321061a5a2732173765332102173a6536352321052732173973191402130321021735371403121306320321021739143607275a1a3714371703121303210 1 10 (127608652450449) box27686_21_gram1401 box27686_21_gram1402
private theorem box27686_21_gram1400_checked : box27686_21_gram1400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1394_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1400_run box27686_21_gram1400_left_eq box27686_21_gram1400_right_eq box27686_21_gram1401_checked box27686_21_gram1402_checked

def box27686_21_gram1394 : Tree 12 := .split 4 0x9230213032102173 1 7 (-59244553927813) box27686_21_gram1395 box27686_21_gram1400
theorem box27686_21_gram1394_checked : box27686_21_gram1394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1382_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1394_run box27686_21_gram1394_left_eq box27686_21_gram1394_right_eq box27686_21_gram1395_checked box27686_21_gram1400_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
