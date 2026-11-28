module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

/-! # Gram checks for row 19941 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_18_gram326_run : box19941_18_gram288_right.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram288_right :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram288_right

private def box19941_18_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram288_right 0 0 3 11 (-80588626523383) false).map Grid.toRows)
private def box19941_18_gram326_left : Option (Grid 12) := box19941_18_gram326_leftRows.map Grid.ofRows
private theorem box19941_18_gram326_left_eq : splitChild? row19941Orientation.signs box19941_18_gram288_right 0 0 3 11 (-80588626523383) false = box19941_18_gram326_left := by decide +kernel

private def box19941_18_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram288_right 0 0 3 11 (-80588626523383) true).map Grid.toRows)
private def box19941_18_gram326_right : Option (Grid 12) := box19941_18_gram326_rightRows.map Grid.ofRows
private theorem box19941_18_gram326_right_eq : splitChild? row19941Orientation.signs box19941_18_gram288_right 0 0 3 11 (-80588626523383) true = box19941_18_gram326_right := by decide +kernel

private def box19941_18_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram326_left.bind (run row19941Orientation.signs 4 0xb73174bab153b731))).map Grid.toRows)
private def box19941_18_gram327_run0 : Option (Grid 12) := box19941_18_gram327_run0Rows.map Grid.ofRows
private theorem box19941_18_gram327_run0_eq : (box19941_18_gram326_left.bind (run row19941Orientation.signs 4 0xb73174bab153b731)) = box19941_18_gram327_run0 := by decide +kernel

private theorem box19941_18_gram327_run : box19941_18_gram326_left.bind (run row19941Orientation.signs 4 0xb73174bab153b731) = box19941_18_gram327_run0 :=
  box19941_18_gram327_run0_eq

private def box19941_18_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram327_run0 0 0 4 11 (161302494906259) false).map Grid.toRows)
private def box19941_18_gram327_left : Option (Grid 12) := box19941_18_gram327_leftRows.map Grid.ofRows
private theorem box19941_18_gram327_left_eq : splitChild? row19941Orientation.signs box19941_18_gram327_run0 0 0 4 11 (161302494906259) false = box19941_18_gram327_left := by decide +kernel

private def box19941_18_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram327_run0 0 0 4 11 (161302494906259) true).map Grid.toRows)
private def box19941_18_gram327_right : Option (Grid 12) := box19941_18_gram327_rightRows.map Grid.ofRows
private theorem box19941_18_gram327_right_eq : splitChild? row19941Orientation.signs box19941_18_gram327_run0 0 0 4 11 (161302494906259) true = box19941_18_gram327_right := by decide +kernel

private def box19941_18_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram327_left.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_18_gram328_run0 : Option (Grid 12) := box19941_18_gram328_run0Rows.map Grid.ofRows
private theorem box19941_18_gram328_run0_eq : (box19941_18_gram327_left.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_18_gram328_run0 := by decide +kernel

private theorem box19941_18_gram328_run : box19941_18_gram327_left.bind (run row19941Orientation.signs 1 0x74ba) = box19941_18_gram328_run0 :=
  box19941_18_gram328_run0_eq

private def box19941_18_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram328_run0 0 0 1 11 (148745543128864) false).map Grid.toRows)
private def box19941_18_gram328_left : Option (Grid 12) := box19941_18_gram328_leftRows.map Grid.ofRows
private theorem box19941_18_gram328_left_eq : splitChild? row19941Orientation.signs box19941_18_gram328_run0 0 0 1 11 (148745543128864) false = box19941_18_gram328_left := by decide +kernel

private def box19941_18_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram328_run0 0 0 1 11 (148745543128864) true).map Grid.toRows)
private def box19941_18_gram328_right : Option (Grid 12) := box19941_18_gram328_rightRows.map Grid.ofRows
private theorem box19941_18_gram328_right_eq : splitChild? row19941Orientation.signs box19941_18_gram328_run0 0 0 1 11 (148745543128864) true = box19941_18_gram328_right := by decide +kernel

private def box19941_18_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram328_left.bind (run row19941Orientation.signs 32 0x31202196927661849174615265328691849163917291926184b08190648097402130612093109210321064a7219661846084917490748073906261526532869184916391b08197618741923184b064806120931074ba81b960b97094618491749074b073807390628691847193719761874192316480612081b961b960b970946184b974917490749062b69186919761b741612074ba60b9b6a764a7b7a487946184b974a674917490749062869184719371b74187419231648074ba81b964a797b4b7a487946194b974917486919081867184719371b7418741904174ba81b997b4b7a48794619491748471b741874174ba64a797b4b7a491a48794b974a974a174b74184b074bab741b03174ba81b3b051b741))).map Grid.toRows)
private def box19941_18_gram329_run0 : Option (Grid 12) := box19941_18_gram329_run0Rows.map Grid.ofRows
private theorem box19941_18_gram329_run0_eq : (box19941_18_gram328_left.bind (run row19941Orientation.signs 32 0x31202196927661849174615265328691849163917291926184b08190648097402130612093109210321064a7219661846084917490748073906261526532869184916391b08197618741923184b064806120931074ba81b960b97094618491749074b073807390628691847193719761874192316480612081b961b960b970946184b974917490749062b69186919761b741612074ba60b9b6a764a7b7a487946184b974a674917490749062869184719371b74187419231648074ba81b964a797b4b7a487946194b974917486919081867184719371b7418741904174ba81b997b4b7a48794619491748471b741874174ba64a797b4b7a491a48794b974a974a174b74184b074bab741b03174ba81b3b051b741)) = box19941_18_gram329_run0 := by decide +kernel

private def box19941_18_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram329_run0.bind (run row19941Orientation.signs 32 0x31202196927661849174615265328691849163917291926184b08190648097402130612093109210321064a7219661846084917490748073906261526532869184916391b08197618741923184b064806120931074ba81b960b97094618491749074b073807390628691847193719761874192316480612081b961b960b970946184b974917490749062b69186919761b741612074ba60b9b6a764a7b7a487946184b974a674917490749062869184719371b74187419231648074ba81b964a797b4b7a487946194b97491748691908186718471))).map Grid.toRows)
private def box19941_18_gram329_run32 : Option (Grid 12) := box19941_18_gram329_run32Rows.map Grid.ofRows
private theorem box19941_18_gram329_run32_eq : (box19941_18_gram329_run0.bind (run row19941Orientation.signs 32 0x31202196927661849174615265328691849163917291926184b08190648097402130612093109210321064a7219661846084917490748073906261526532869184916391b08197618741923184b064806120931074ba81b960b97094618491749074b073807390628691847193719761874192316480612081b961b960b970946184b974917490749062b69186919761b741612074ba60b9b6a764a7b7a487946184b974a674917490749062869184719371b74187419231648074ba81b964a797b4b7a487946194b97491748691908186718471)) = box19941_18_gram329_run32 := by decide +kernel

private def box19941_18_gram329_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram329_run32.bind (run row19941Orientation.signs 32 0x31202196927661849174615265328691849163917291926184b08190648097402130612093109210321064a7219661846084917490748073906261526532869184916391b08197618741923184b064806120931074ba81b960b97094618491749074b073807390628691847193719761874192316480612081b961b960b970946184b974917490749062b69186919761b7416120))).map Grid.toRows)
private def box19941_18_gram329_run64 : Option (Grid 12) := box19941_18_gram329_run64Rows.map Grid.ofRows
private theorem box19941_18_gram329_run64_eq : (box19941_18_gram329_run32.bind (run row19941Orientation.signs 32 0x31202196927661849174615265328691849163917291926184b08190648097402130612093109210321064a7219661846084917490748073906261526532869184916391b08197618741923184b064806120931074ba81b960b97094618491749074b073807390628691847193719761874192316480612081b961b960b970946184b974917490749062b69186919761b7416120)) = box19941_18_gram329_run64 := by decide +kernel

private def box19941_18_gram329_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram329_run64.bind (run row19941Orientation.signs 32 0x31202196927661849174615265328691849163917291926184b08190648097402130612093109210321064a7219661846084917490748073906261526532869184916391b08197618741923184b0648061209310))).map Grid.toRows)
private def box19941_18_gram329_run96 : Option (Grid 12) := box19941_18_gram329_run96Rows.map Grid.ofRows
private theorem box19941_18_gram329_run96_eq : (box19941_18_gram329_run64.bind (run row19941Orientation.signs 32 0x31202196927661849174615265328691849163917291926184b08190648097402130612093109210321064a7219661846084917490748073906261526532869184916391b08197618741923184b0648061209310)) = box19941_18_gram329_run96 := by decide +kernel

private def box19941_18_gram329_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram329_run96.bind (run row19941Orientation.signs 10 0x3120219692766184917461526532869184916391))).map Grid.toRows)
private def box19941_18_gram329_run128 : Option (Grid 12) := box19941_18_gram329_run128Rows.map Grid.ofRows
private theorem box19941_18_gram329_run128_eq : (box19941_18_gram329_run96.bind (run row19941Orientation.signs 10 0x3120219692766184917461526532869184916391)) = box19941_18_gram329_run128 := by decide +kernel

private theorem box19941_18_gram329_run : box19941_18_gram328_left.bind (run row19941Orientation.signs 138 0x31202196927661849174615265328691849163917291926184b08190648097402130612093109210321064a7219661846084917490748073906261526532869184916391b08197618741923184b064806120931074ba81b960b97094618491749074b073807390628691847193719761874192316480612081b961b960b970946184b974917490749062b69186919761b741612074ba60b9b6a764a7b7a487946184b974a674917490749062869184719371b74187419231648074ba81b964a797b4b7a487946194b974917486919081867184719371b7418741904174ba81b997b4b7a48794619491748471b741874174ba64a797b4b7a491a48794b974a974a174b74184b074bab741b03174ba81b3b051b741) = box19941_18_gram329_run128 :=
  run_from_eq row19941Orientation.signs 32 106 0x31202196927661849174615265328691849163917291926184b08190648097402130612093109210321064a7219661846084917490748073906261526532869184916391b08197618741923184b064806120931074ba81b960b97094618491749074b073807390628691847193719761874192316480612081b961b960b970946184b974917490749062b69186919761b741612074ba60b9b6a764a7b7a487946184b974a674917490749062869184719371b74187419231648074ba81b964a797b4b7a487946194b974917486919081867184719371b7418741904174ba81b997b4b7a48794619491748471b741874174ba64a797b4b7a491a48794b974a974a174b74184b074bab741b03174ba81b3b051b741 box19941_18_gram329_run0_eq (run_from_eq row19941Orientation.signs 32 74 0x31202196927661849174615265328691849163917291926184b08190648097402130612093109210321064a7219661846084917490748073906261526532869184916391b08197618741923184b064806120931074ba81b960b97094618491749074b073807390628691847193719761874192316480612081b961b960b970946184b974917490749062b69186919761b741612074ba60b9b6a764a7b7a487946184b974a674917490749062869184719371b74187419231648074ba81b964a797b4b7a487946194b97491748691908186718471 box19941_18_gram329_run32_eq (run_from_eq row19941Orientation.signs 32 42 0x31202196927661849174615265328691849163917291926184b08190648097402130612093109210321064a7219661846084917490748073906261526532869184916391b08197618741923184b064806120931074ba81b960b97094618491749074b073807390628691847193719761874192316480612081b961b960b970946184b974917490749062b69186919761b7416120 box19941_18_gram329_run64_eq (run_from_eq row19941Orientation.signs 32 10 0x31202196927661849174615265328691849163917291926184b08190648097402130612093109210321064a7219661846084917490748073906261526532869184916391b08197618741923184b0648061209310 box19941_18_gram329_run96_eq (box19941_18_gram329_run128_eq))))

def box19941_18_gram329 : Tree 12 := .close 138 0x31202196927661849174615265328691849163917291926184b08190648097402130612093109210321064a7219661846084917490748073906261526532869184916391b08197618741923184b064806120931074ba81b960b97094618491749074b073807390628691847193719761874192316480612081b961b960b970946184b974917490749062b69186919761b741612074ba60b9b6a764a7b7a487946184b974a674917490749062869184719371b74187419231648074ba81b964a797b4b7a487946194b974917486919081867184719371b7418741904174ba81b997b4b7a48794619491748471b741874174ba64a797b4b7a491a48794b974a974a174b74184b074bab741b03174ba81b3b051b741
private theorem box19941_18_gram329_checked : box19941_18_gram329.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram328_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram329_run (by decide +kernel)

private def box19941_18_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram328_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_18_gram330_run0 : Option (Grid 12) := box19941_18_gram330_run0Rows.map Grid.ofRows
private theorem box19941_18_gram330_run0_eq : (box19941_18_gram328_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_18_gram330_run0 := by decide +kernel

private theorem box19941_18_gram330_run : box19941_18_gram328_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_18_gram330_run0 :=
  box19941_18_gram330_run0_eq

def box19941_18_gram330 : Tree 12 := .close 1 0xb031
private theorem box19941_18_gram330_checked : box19941_18_gram330.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram328_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram330_run (by decide +kernel)

def box19941_18_gram328 : Tree 12 := .split 1 0x74ba 1 11 (148745543128864) box19941_18_gram329 box19941_18_gram330
private theorem box19941_18_gram328_checked : box19941_18_gram328.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram327_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram328_run box19941_18_gram328_left_eq box19941_18_gram328_right_eq box19941_18_gram329_checked box19941_18_gram330_checked

private def box19941_18_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram327_right.bind (run row19941Orientation.signs 8 0x8194917474ba84b974b997b4b7a4b974))).map Grid.toRows)
private def box19941_18_gram331_run0 : Option (Grid 12) := box19941_18_gram331_run0Rows.map Grid.ofRows
private theorem box19941_18_gram331_run0_eq : (box19941_18_gram327_right.bind (run row19941Orientation.signs 8 0x8194917474ba84b974b997b4b7a4b974)) = box19941_18_gram331_run0 := by decide +kernel

private theorem box19941_18_gram331_run : box19941_18_gram327_right.bind (run row19941Orientation.signs 8 0x8194917474ba84b974b997b4b7a4b974) = box19941_18_gram331_run0 :=
  box19941_18_gram331_run0_eq

def box19941_18_gram331 : Tree 12 := .close 8 0x8194917474ba84b974b997b4b7a4b974
private theorem box19941_18_gram331_checked : box19941_18_gram331.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram327_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram331_run (by decide +kernel)

def box19941_18_gram327 : Tree 12 := .split 4 0xb73174bab153b731 4 11 (161302494906259) box19941_18_gram328 box19941_18_gram331
private theorem box19941_18_gram327_checked : box19941_18_gram327.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram326_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram327_run box19941_18_gram327_left_eq box19941_18_gram327_right_eq box19941_18_gram328_checked box19941_18_gram331_checked

private def box19941_18_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram326_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_18_gram332_run0 : Option (Grid 12) := box19941_18_gram332_run0Rows.map Grid.ofRows
private theorem box19941_18_gram332_run0_eq : (box19941_18_gram326_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_18_gram332_run0 := by decide +kernel

private theorem box19941_18_gram332_run : box19941_18_gram326_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_18_gram332_run0 :=
  box19941_18_gram332_run0_eq

private def box19941_18_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram332_run0 0 0 1 11 (161302494906259) false).map Grid.toRows)
private def box19941_18_gram332_left : Option (Grid 12) := box19941_18_gram332_leftRows.map Grid.ofRows
private theorem box19941_18_gram332_left_eq : splitChild? row19941Orientation.signs box19941_18_gram332_run0 0 0 1 11 (161302494906259) false = box19941_18_gram332_left := by decide +kernel

private def box19941_18_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram332_run0 0 0 1 11 (161302494906259) true).map Grid.toRows)
private def box19941_18_gram332_right : Option (Grid 12) := box19941_18_gram332_rightRows.map Grid.ofRows
private theorem box19941_18_gram332_right_eq : splitChild? row19941Orientation.signs box19941_18_gram332_run0 0 0 1 11 (161302494906259) true = box19941_18_gram332_right := by decide +kernel

private def box19941_18_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram332_left.bind (run row19941Orientation.signs 3 0x708181b0b051))).map Grid.toRows)
private def box19941_18_gram333_run0 : Option (Grid 12) := box19941_18_gram333_run0Rows.map Grid.ofRows
private theorem box19941_18_gram333_run0_eq : (box19941_18_gram332_left.bind (run row19941Orientation.signs 3 0x708181b0b051)) = box19941_18_gram333_run0 := by decide +kernel

private theorem box19941_18_gram333_run : box19941_18_gram332_left.bind (run row19941Orientation.signs 3 0x708181b0b051) = box19941_18_gram333_run0 :=
  box19941_18_gram333_run0_eq

private def box19941_18_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram333_run0 0 0 4 11 (161302494906259) false).map Grid.toRows)
private def box19941_18_gram333_left : Option (Grid 12) := box19941_18_gram333_leftRows.map Grid.ofRows
private theorem box19941_18_gram333_left_eq : splitChild? row19941Orientation.signs box19941_18_gram333_run0 0 0 4 11 (161302494906259) false = box19941_18_gram333_left := by decide +kernel

private def box19941_18_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram333_run0 0 0 4 11 (161302494906259) true).map Grid.toRows)
private def box19941_18_gram333_right : Option (Grid 12) := box19941_18_gram333_rightRows.map Grid.ofRows
private theorem box19941_18_gram333_right_eq : splitChild? row19941Orientation.signs box19941_18_gram333_run0 0 0 4 11 (161302494906259) true = box19941_18_gram333_right := by decide +kernel

private theorem box19941_18_gram334_run : box19941_18_gram333_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram333_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram333_left

private def box19941_18_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram333_left 0 0 3 11 (-51953016692649) false).map Grid.toRows)
private def box19941_18_gram334_left : Option (Grid 12) := box19941_18_gram334_leftRows.map Grid.ofRows
private theorem box19941_18_gram334_left_eq : splitChild? row19941Orientation.signs box19941_18_gram333_left 0 0 3 11 (-51953016692649) false = box19941_18_gram334_left := by decide +kernel

private def box19941_18_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram333_left 0 0 3 11 (-51953016692649) true).map Grid.toRows)
private def box19941_18_gram334_right : Option (Grid 12) := box19941_18_gram334_rightRows.map Grid.ofRows
private theorem box19941_18_gram334_right_eq : splitChild? row19941Orientation.signs box19941_18_gram333_left 0 0 3 11 (-51953016692649) true = box19941_18_gram334_right := by decide +kernel

private def box19941_18_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram334_left.bind (run row19941Orientation.signs 3 0x43baa2b5b253))).map Grid.toRows)
private def box19941_18_gram335_run0 : Option (Grid 12) := box19941_18_gram335_run0Rows.map Grid.ofRows
private theorem box19941_18_gram335_run0_eq : (box19941_18_gram334_left.bind (run row19941Orientation.signs 3 0x43baa2b5b253)) = box19941_18_gram335_run0 := by decide +kernel

private theorem box19941_18_gram335_run : box19941_18_gram334_left.bind (run row19941Orientation.signs 3 0x43baa2b5b253) = box19941_18_gram335_run0 :=
  box19941_18_gram335_run0_eq

private def box19941_18_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram335_run0 0 0 1 11 (138304980232201) false).map Grid.toRows)
private def box19941_18_gram335_left : Option (Grid 12) := box19941_18_gram335_leftRows.map Grid.ofRows
private theorem box19941_18_gram335_left_eq : splitChild? row19941Orientation.signs box19941_18_gram335_run0 0 0 1 11 (138304980232201) false = box19941_18_gram335_left := by decide +kernel

private def box19941_18_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram335_run0 0 0 1 11 (138304980232201) true).map Grid.toRows)
private def box19941_18_gram335_right : Option (Grid 12) := box19941_18_gram335_rightRows.map Grid.ofRows
private theorem box19941_18_gram335_right_eq : splitChild? row19941Orientation.signs box19941_18_gram335_run0 0 0 1 11 (138304980232201) true = box19941_18_gram335_right := by decide +kernel

private def box19941_18_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram335_left.bind (run row19941Orientation.signs 32 0xb6326391b29121306120321021b993b86198b6a786a7b9749174a8b392b39783a65365326032b741321074ba63b993b8a3b7b6a7b974a67487b3a5b3b7412130321074baa3b721b5b74174baa5b1b74181b074baa1b4b051b721))).map Grid.toRows)
private def box19941_18_gram336_run0 : Option (Grid 12) := box19941_18_gram336_run0Rows.map Grid.ofRows
private theorem box19941_18_gram336_run0_eq : (box19941_18_gram335_left.bind (run row19941Orientation.signs 32 0xb6326391b29121306120321021b993b86198b6a786a7b9749174a8b392b39783a65365326032b741321074ba63b993b8a3b7b6a7b974a67487b3a5b3b7412130321074baa3b721b5b74174baa5b1b74181b074baa1b4b051b721)) = box19941_18_gram336_run0 := by decide +kernel

private def box19941_18_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram336_run0.bind (run row19941Orientation.signs 13 0xb6326391b29121306120321021b993b86198b6a786a7b9749174))).map Grid.toRows)
private def box19941_18_gram336_run32 : Option (Grid 12) := box19941_18_gram336_run32Rows.map Grid.ofRows
private theorem box19941_18_gram336_run32_eq : (box19941_18_gram336_run0.bind (run row19941Orientation.signs 13 0xb6326391b29121306120321021b993b86198b6a786a7b9749174)) = box19941_18_gram336_run32 := by decide +kernel

private theorem box19941_18_gram336_run : box19941_18_gram335_left.bind (run row19941Orientation.signs 45 0xb6326391b29121306120321021b993b86198b6a786a7b9749174a8b392b39783a65365326032b741321074ba63b993b8a3b7b6a7b974a67487b3a5b3b7412130321074baa3b721b5b74174baa5b1b74181b074baa1b4b051b721) = box19941_18_gram336_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0xb6326391b29121306120321021b993b86198b6a786a7b9749174a8b392b39783a65365326032b741321074ba63b993b8a3b7b6a7b974a67487b3a5b3b7412130321074baa3b721b5b74174baa5b1b74181b074baa1b4b051b721 box19941_18_gram336_run0_eq (box19941_18_gram336_run32_eq)

def box19941_18_gram336 : Tree 12 := .close 45 0xb6326391b29121306120321021b993b86198b6a786a7b9749174a8b392b39783a65365326032b741321074ba63b993b8a3b7b6a7b974a67487b3a5b3b7412130321074baa3b721b5b74174baa5b1b74181b074baa1b4b051b721
private theorem box19941_18_gram336_checked : box19941_18_gram336.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram335_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram336_run (by decide +kernel)

private def box19941_18_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram335_right.bind (run row19941Orientation.signs 32 0xa043a36263b0b6906370431060b9b6a74097a2967094b974a9749074a2b3a65390b2653292b16391b981b74190419731903174ba93b8a3b7b9749174a5b39783b7418741403174ba93b8a3b79184b974a5b1b08184714351b741873184b074baa1b481b354b1b051b731))).map Grid.toRows)
private def box19941_18_gram337_run0 : Option (Grid 12) := box19941_18_gram337_run0Rows.map Grid.ofRows
private theorem box19941_18_gram337_run0_eq : (box19941_18_gram335_right.bind (run row19941Orientation.signs 32 0xa043a36263b0b6906370431060b9b6a74097a2967094b974a9749074a2b3a65390b2653292b16391b981b74190419731903174ba93b8a3b7b9749174a5b39783b7418741403174ba93b8a3b79184b974a5b1b08184714351b741873184b074baa1b481b354b1b051b731)) = box19941_18_gram337_run0 := by decide +kernel

private def box19941_18_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram337_run0.bind (run row19941Orientation.signs 21 0xa043a36263b0b6906370431060b9b6a74097a2967094b974a9749074a2b3a65390b2653292b16391b981))).map Grid.toRows)
private def box19941_18_gram337_run32 : Option (Grid 12) := box19941_18_gram337_run32Rows.map Grid.ofRows
private theorem box19941_18_gram337_run32_eq : (box19941_18_gram337_run0.bind (run row19941Orientation.signs 21 0xa043a36263b0b6906370431060b9b6a74097a2967094b974a9749074a2b3a65390b2653292b16391b981)) = box19941_18_gram337_run32 := by decide +kernel

private theorem box19941_18_gram337_run : box19941_18_gram335_right.bind (run row19941Orientation.signs 53 0xa043a36263b0b6906370431060b9b6a74097a2967094b974a9749074a2b3a65390b2653292b16391b981b74190419731903174ba93b8a3b7b9749174a5b39783b7418741403174ba93b8a3b79184b974a5b1b08184714351b741873184b074baa1b481b354b1b051b731) = box19941_18_gram337_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0xa043a36263b0b6906370431060b9b6a74097a2967094b974a9749074a2b3a65390b2653292b16391b981b74190419731903174ba93b8a3b7b9749174a5b39783b7418741403174ba93b8a3b79184b974a5b1b08184714351b741873184b074baa1b481b354b1b051b731 box19941_18_gram337_run0_eq (box19941_18_gram337_run32_eq)

def box19941_18_gram337 : Tree 12 := .close 53 0xa043a36263b0b6906370431060b9b6a74097a2967094b974a9749074a2b3a65390b2653292b16391b981b74190419731903174ba93b8a3b7b9749174a5b39783b7418741403174ba93b8a3b79184b974a5b1b08184714351b741873184b074baa1b481b354b1b051b731
private theorem box19941_18_gram337_checked : box19941_18_gram337.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram335_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram337_run (by decide +kernel)

def box19941_18_gram335 : Tree 12 := .split 3 0x43baa2b5b253 1 11 (138304980232201) box19941_18_gram336 box19941_18_gram337
private theorem box19941_18_gram335_checked : box19941_18_gram335.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram334_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram335_run box19941_18_gram335_left_eq box19941_18_gram335_right_eq box19941_18_gram336_checked box19941_18_gram337_checked

private def box19941_18_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram334_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253))).map Grid.toRows)
private def box19941_18_gram338_run0 : Option (Grid 12) := box19941_18_gram338_run0Rows.map Grid.ofRows
private theorem box19941_18_gram338_run0_eq : (box19941_18_gram334_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253)) = box19941_18_gram338_run0 := by decide +kernel

private theorem box19941_18_gram338_run : box19941_18_gram334_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253) = box19941_18_gram338_run0 :=
  box19941_18_gram338_run0_eq

def box19941_18_gram338 : Tree 12 := .close 9 0x632063b260b2b67132b0b730b683b083b253
private theorem box19941_18_gram338_checked : box19941_18_gram338.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram334_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram338_run (by decide +kernel)

def box19941_18_gram334 : Tree 12 := .split 0 0x0 3 11 (-51953016692649) box19941_18_gram335 box19941_18_gram338
private theorem box19941_18_gram334_checked : box19941_18_gram334.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram333_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram334_run box19941_18_gram334_left_eq box19941_18_gram334_right_eq box19941_18_gram335_checked box19941_18_gram338_checked

private def box19941_18_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram333_right.bind (run row19941Orientation.signs 2 0xb9a484b0))).map Grid.toRows)
private def box19941_18_gram339_run0 : Option (Grid 12) := box19941_18_gram339_run0Rows.map Grid.ofRows
private theorem box19941_18_gram339_run0_eq : (box19941_18_gram333_right.bind (run row19941Orientation.signs 2 0xb9a484b0)) = box19941_18_gram339_run0 := by decide +kernel

private theorem box19941_18_gram339_run : box19941_18_gram333_right.bind (run row19941Orientation.signs 2 0xb9a484b0) = box19941_18_gram339_run0 :=
  box19941_18_gram339_run0_eq

private def box19941_18_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram339_run0 0 0 3 11 (-51953016692649) false).map Grid.toRows)
private def box19941_18_gram339_left : Option (Grid 12) := box19941_18_gram339_leftRows.map Grid.ofRows
private theorem box19941_18_gram339_left_eq : splitChild? row19941Orientation.signs box19941_18_gram339_run0 0 0 3 11 (-51953016692649) false = box19941_18_gram339_left := by decide +kernel

private def box19941_18_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram339_run0 0 0 3 11 (-51953016692649) true).map Grid.toRows)
private def box19941_18_gram339_right : Option (Grid 12) := box19941_18_gram339_rightRows.map Grid.ofRows
private theorem box19941_18_gram339_right_eq : splitChild? row19941Orientation.signs box19941_18_gram339_run0 0 0 3 11 (-51953016692649) true = box19941_18_gram339_right := by decide +kernel

private def box19941_18_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram339_left.bind (run row19941Orientation.signs 1 0xb253))).map Grid.toRows)
private def box19941_18_gram340_run0 : Option (Grid 12) := box19941_18_gram340_run0Rows.map Grid.ofRows
private theorem box19941_18_gram340_run0_eq : (box19941_18_gram339_left.bind (run row19941Orientation.signs 1 0xb253)) = box19941_18_gram340_run0 := by decide +kernel

private theorem box19941_18_gram340_run : box19941_18_gram339_left.bind (run row19941Orientation.signs 1 0xb253) = box19941_18_gram340_run0 :=
  box19941_18_gram340_run0_eq

private def box19941_18_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram340_run0 0 0 1 11 (138304980232201) false).map Grid.toRows)
private def box19941_18_gram340_left : Option (Grid 12) := box19941_18_gram340_leftRows.map Grid.ofRows
private theorem box19941_18_gram340_left_eq : splitChild? row19941Orientation.signs box19941_18_gram340_run0 0 0 1 11 (138304980232201) false = box19941_18_gram340_left := by decide +kernel

private def box19941_18_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram340_run0 0 0 1 11 (138304980232201) true).map Grid.toRows)
private def box19941_18_gram340_right : Option (Grid 12) := box19941_18_gram340_rightRows.map Grid.ofRows
private theorem box19941_18_gram340_right_eq : splitChild? row19941Orientation.signs box19941_18_gram340_run0 0 0 1 11 (138304980232201) true = box19941_18_gram340_right := by decide +kernel

private def box19941_18_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram340_left.bind (run row19941Orientation.signs 17 0x819491749783874174ba93b8b7a4b74184b0b48074ba4081b74181b074bab051b721))).map Grid.toRows)
private def box19941_18_gram341_run0 : Option (Grid 12) := box19941_18_gram341_run0Rows.map Grid.ofRows
private theorem box19941_18_gram341_run0_eq : (box19941_18_gram340_left.bind (run row19941Orientation.signs 17 0x819491749783874174ba93b8b7a4b74184b0b48074ba4081b74181b074bab051b721)) = box19941_18_gram341_run0 := by decide +kernel

private theorem box19941_18_gram341_run : box19941_18_gram340_left.bind (run row19941Orientation.signs 17 0x819491749783874174ba93b8b7a4b74184b0b48074ba4081b74181b074bab051b721) = box19941_18_gram341_run0 :=
  box19941_18_gram341_run0_eq

def box19941_18_gram341 : Tree 12 := .close 17 0x819491749783874174ba93b8b7a4b74184b0b48074ba4081b74181b074bab051b721
private theorem box19941_18_gram341_checked : box19941_18_gram341.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram340_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram341_run (by decide +kernel)

private def box19941_18_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram340_right.bind (run row19941Orientation.signs 13 0x40b8849787949784874184b074ba81b3b0814081b051b73181b0))).map Grid.toRows)
private def box19941_18_gram342_run0 : Option (Grid 12) := box19941_18_gram342_run0Rows.map Grid.ofRows
private theorem box19941_18_gram342_run0_eq : (box19941_18_gram340_right.bind (run row19941Orientation.signs 13 0x40b8849787949784874184b074ba81b3b0814081b051b73181b0)) = box19941_18_gram342_run0 := by decide +kernel

private theorem box19941_18_gram342_run : box19941_18_gram340_right.bind (run row19941Orientation.signs 13 0x40b8849787949784874184b074ba81b3b0814081b051b73181b0) = box19941_18_gram342_run0 :=
  box19941_18_gram342_run0_eq

def box19941_18_gram342 : Tree 12 := .close 13 0x40b8849787949784874184b074ba81b3b0814081b051b73181b0
private theorem box19941_18_gram342_checked : box19941_18_gram342.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram340_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram342_run (by decide +kernel)

def box19941_18_gram340 : Tree 12 := .split 1 0xb253 1 11 (138304980232201) box19941_18_gram341 box19941_18_gram342
private theorem box19941_18_gram340_checked : box19941_18_gram340.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram339_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram340_run box19941_18_gram340_left_eq box19941_18_gram340_right_eq box19941_18_gram341_checked box19941_18_gram342_checked

private def box19941_18_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram339_right.bind (run row19941Orientation.signs 9 0xb362b652653232b063b993b8b683b083b253))).map Grid.toRows)
private def box19941_18_gram343_run0 : Option (Grid 12) := box19941_18_gram343_run0Rows.map Grid.ofRows
private theorem box19941_18_gram343_run0_eq : (box19941_18_gram339_right.bind (run row19941Orientation.signs 9 0xb362b652653232b063b993b8b683b083b253)) = box19941_18_gram343_run0 := by decide +kernel

private theorem box19941_18_gram343_run : box19941_18_gram339_right.bind (run row19941Orientation.signs 9 0xb362b652653232b063b993b8b683b083b253) = box19941_18_gram343_run0 :=
  box19941_18_gram343_run0_eq

def box19941_18_gram343 : Tree 12 := .close 9 0xb362b652653232b063b993b8b683b083b253
private theorem box19941_18_gram343_checked : box19941_18_gram343.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram339_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram343_run (by decide +kernel)

def box19941_18_gram339 : Tree 12 := .split 2 0xb9a484b0 3 11 (-51953016692649) box19941_18_gram340 box19941_18_gram343
private theorem box19941_18_gram339_checked : box19941_18_gram339.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram333_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram339_run box19941_18_gram339_left_eq box19941_18_gram339_right_eq box19941_18_gram340_checked box19941_18_gram343_checked

def box19941_18_gram333 : Tree 12 := .split 3 0x708181b0b051 4 11 (161302494906259) box19941_18_gram334 box19941_18_gram339
private theorem box19941_18_gram333_checked : box19941_18_gram333.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram332_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram333_run box19941_18_gram333_left_eq box19941_18_gram333_right_eq box19941_18_gram334_checked box19941_18_gram339_checked

private def box19941_18_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram332_right.bind (run row19941Orientation.signs 3 0x6153638181b3))).map Grid.toRows)
private def box19941_18_gram344_run0 : Option (Grid 12) := box19941_18_gram344_run0Rows.map Grid.ofRows
private theorem box19941_18_gram344_run0_eq : (box19941_18_gram332_right.bind (run row19941Orientation.signs 3 0x6153638181b3)) = box19941_18_gram344_run0 := by decide +kernel

private theorem box19941_18_gram344_run : box19941_18_gram332_right.bind (run row19941Orientation.signs 3 0x6153638181b3) = box19941_18_gram344_run0 :=
  box19941_18_gram344_run0_eq

private def box19941_18_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram344_run0 0 0 4 11 (161302494906259) false).map Grid.toRows)
private def box19941_18_gram344_left : Option (Grid 12) := box19941_18_gram344_leftRows.map Grid.ofRows
private theorem box19941_18_gram344_left_eq : splitChild? row19941Orientation.signs box19941_18_gram344_run0 0 0 4 11 (161302494906259) false = box19941_18_gram344_left := by decide +kernel

private def box19941_18_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram344_run0 0 0 4 11 (161302494906259) true).map Grid.toRows)
private def box19941_18_gram344_right : Option (Grid 12) := box19941_18_gram344_rightRows.map Grid.ofRows
private theorem box19941_18_gram344_right_eq : splitChild? row19941Orientation.signs box19941_18_gram344_run0 0 0 4 11 (161302494906259) true = box19941_18_gram344_right := by decide +kernel

private def box19941_18_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram344_left.bind (run row19941Orientation.signs 17 0xb031b386b6326381b652615265326381618361526532638181b3b253b341435154b1))).map Grid.toRows)
private def box19941_18_gram345_run0 : Option (Grid 12) := box19941_18_gram345_run0Rows.map Grid.ofRows
private theorem box19941_18_gram345_run0_eq : (box19941_18_gram344_left.bind (run row19941Orientation.signs 17 0xb031b386b6326381b652615265326381618361526532638181b3b253b341435154b1)) = box19941_18_gram345_run0 := by decide +kernel

private theorem box19941_18_gram345_run : box19941_18_gram344_left.bind (run row19941Orientation.signs 17 0xb031b386b6326381b652615265326381618361526532638181b3b253b341435154b1) = box19941_18_gram345_run0 :=
  box19941_18_gram345_run0_eq

def box19941_18_gram345 : Tree 12 := .close 17 0xb031b386b6326381b652615265326381618361526532638181b3b253b341435154b1
private theorem box19941_18_gram345_checked : box19941_18_gram345.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram344_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram345_run (by decide +kernel)

private def box19941_18_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram344_right.bind (run row19941Orientation.signs 1 0x41b8))).map Grid.toRows)
private def box19941_18_gram346_run0 : Option (Grid 12) := box19941_18_gram346_run0Rows.map Grid.ofRows
private theorem box19941_18_gram346_run0_eq : (box19941_18_gram344_right.bind (run row19941Orientation.signs 1 0x41b8)) = box19941_18_gram346_run0 := by decide +kernel

private theorem box19941_18_gram346_run : box19941_18_gram344_right.bind (run row19941Orientation.signs 1 0x41b8) = box19941_18_gram346_run0 :=
  box19941_18_gram346_run0_eq

def box19941_18_gram346 : Tree 12 := .close 1 0x41b8
private theorem box19941_18_gram346_checked : box19941_18_gram346.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram344_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram346_run (by decide +kernel)

def box19941_18_gram344 : Tree 12 := .split 3 0x6153638181b3 4 11 (161302494906259) box19941_18_gram345 box19941_18_gram346
private theorem box19941_18_gram344_checked : box19941_18_gram344.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram332_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram344_run box19941_18_gram344_left_eq box19941_18_gram344_right_eq box19941_18_gram345_checked box19941_18_gram346_checked

def box19941_18_gram332 : Tree 12 := .split 1 0xb083 1 11 (161302494906259) box19941_18_gram333 box19941_18_gram344
private theorem box19941_18_gram332_checked : box19941_18_gram332.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram326_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram332_run box19941_18_gram332_left_eq box19941_18_gram332_right_eq box19941_18_gram333_checked box19941_18_gram344_checked

def box19941_18_gram326 : Tree 12 := .split 0 0x0 3 11 (-80588626523383) box19941_18_gram327 box19941_18_gram332
theorem box19941_18_gram326_checked : box19941_18_gram326.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram288_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram326_run box19941_18_gram326_left_eq box19941_18_gram326_right_eq box19941_18_gram327_checked box19941_18_gram332_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
