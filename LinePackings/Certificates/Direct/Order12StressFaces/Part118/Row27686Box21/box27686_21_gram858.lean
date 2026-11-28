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
private def box27686_21_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram857_left.bind (run row27686Orientation.signs 4 0x321075a121303210))).map Grid.toRows)
private def box27686_21_gram858_run0 : Option (Grid 12) := box27686_21_gram858_run0Rows.map Grid.ofRows
private theorem box27686_21_gram858_run0_eq : (box27686_21_gram857_left.bind (run row27686Orientation.signs 4 0x321075a121303210)) = box27686_21_gram858_run0 := by decide +kernel

private theorem box27686_21_gram858_run : box27686_21_gram857_left.bind (run row27686Orientation.signs 4 0x321075a121303210) = box27686_21_gram858_run0 :=
  box27686_21_gram858_run0_eq

private def box27686_21_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram858_run0 0 0 3 7 (53600824158824) false).map Grid.toRows)
private def box27686_21_gram858_left : Option (Grid 12) := box27686_21_gram858_leftRows.map Grid.ofRows
private theorem box27686_21_gram858_left_eq : splitChild? row27686Orientation.signs box27686_21_gram858_run0 0 0 3 7 (53600824158824) false = box27686_21_gram858_left := by decide +kernel

private def box27686_21_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram858_run0 0 0 3 7 (53600824158824) true).map Grid.toRows)
private def box27686_21_gram858_right : Option (Grid 12) := box27686_21_gram858_rightRows.map Grid.ofRows
private theorem box27686_21_gram858_right_eq : splitChild? row27686Orientation.signs box27686_21_gram858_run0 0 0 3 7 (53600824158824) true = box27686_21_gram858_right := by decide +kernel

private def box27686_21_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram858_left.bind (run row27686Orientation.signs 30 0x8490321081732173807387a12130321021739830213032102173213032108173217380736372703287a1213032102173213032108173217387a18471))).map Grid.toRows)
private def box27686_21_gram859_run0 : Option (Grid 12) := box27686_21_gram859_run0Rows.map Grid.ofRows
private theorem box27686_21_gram859_run0_eq : (box27686_21_gram858_left.bind (run row27686Orientation.signs 30 0x8490321081732173807387a12130321021739830213032102173213032108173217380736372703287a1213032102173213032108173217387a18471)) = box27686_21_gram859_run0 := by decide +kernel

private theorem box27686_21_gram859_run : box27686_21_gram858_left.bind (run row27686Orientation.signs 30 0x8490321081732173807387a12130321021739830213032102173213032108173217380736372703287a1213032102173213032108173217387a18471) = box27686_21_gram859_run0 :=
  box27686_21_gram859_run0_eq

private def box27686_21_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram859_run0 0 0 1 7 (-36381919437511) false).map Grid.toRows)
private def box27686_21_gram859_left : Option (Grid 12) := box27686_21_gram859_leftRows.map Grid.ofRows
private theorem box27686_21_gram859_left_eq : splitChild? row27686Orientation.signs box27686_21_gram859_run0 0 0 1 7 (-36381919437511) false = box27686_21_gram859_left := by decide +kernel

private def box27686_21_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram859_run0 0 0 1 7 (-36381919437511) true).map Grid.toRows)
private def box27686_21_gram859_right : Option (Grid 12) := box27686_21_gram859_rightRows.map Grid.ofRows
private theorem box27686_21_gram859_right_eq : splitChild? row27686Orientation.signs box27686_21_gram859_run0 0 0 1 7 (-36381919437511) true = box27686_21_gram859_right := by decide +kernel

private def box27686_21_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram859_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a56375a974a67386739573763295419731984063b996b8b398917390318621984061a5917497838273917381738073a653635287a1847140318493a98397835273817387a184a1547153714371984084a743a78173807387a175a1a471a3717031))).map Grid.toRows)
private def box27686_21_gram860_run0 : Option (Grid 12) := box27686_21_gram860_run0Rows.map Grid.ofRows
private theorem box27686_21_gram860_run0_eq : (box27686_21_gram859_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a56375a974a67386739573763295419731984063b996b8b398917390318621984061a5917497838273917381738073a653635287a1847140318493a98397835273817387a184a1547153714371984084a743a78173807387a175a1a471a3717031)) = box27686_21_gram860_run0 := by decide +kernel

private def box27686_21_gram860_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram860_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b696a56375a974a67386739573763295419731984063b996b8b3989173903186219840))).map Grid.toRows)
private def box27686_21_gram860_run32 : Option (Grid 12) := box27686_21_gram860_run32Rows.map Grid.ofRows
private theorem box27686_21_gram860_run32_eq : (box27686_21_gram860_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b696a56375a974a67386739573763295419731984063b996b8b3989173903186219840)) = box27686_21_gram860_run32 := by decide +kernel

private theorem box27686_21_gram860_run : box27686_21_gram859_left.bind (run row27686Orientation.signs 53 0x63b996b8b39898b696a56375a974a67386739573763295419731984063b996b8b398917390318621984061a5917497838273917381738073a653635287a1847140318493a98397835273817387a184a1547153714371984084a743a78173807387a175a1a471a3717031) = box27686_21_gram860_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b996b8b39898b696a56375a974a67386739573763295419731984063b996b8b398917390318621984061a5917497838273917381738073a653635287a1847140318493a98397835273817387a184a1547153714371984084a743a78173807387a175a1a471a3717031 box27686_21_gram860_run0_eq (box27686_21_gram860_run32_eq)

def box27686_21_gram860 : Tree 12 := .close 53 0x63b996b8b39898b696a56375a974a67386739573763295419731984063b996b8b398917390318621984061a5917497838273917381738073a653635287a1847140318493a98397835273817387a184a1547153714371984084a743a78173807387a175a1a471a3717031
private theorem box27686_21_gram860_checked : box27686_21_gram860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram859_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram860_run (by decide +kernel)

private def box27686_21_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram859_right.bind (run row27686Orientation.signs 32 0x21a52165a27361735263a3826382763286716371826132106387618761758273817376326387763287a186212130321063a8a685857363526152a62186212130321061a5a2738273527381732173a6537653635287a153712130321052738173217387a175a1a3715371))).map Grid.toRows)
private def box27686_21_gram861_run0 : Option (Grid 12) := box27686_21_gram861_run0Rows.map Grid.ofRows
private theorem box27686_21_gram861_run0_eq : (box27686_21_gram859_right.bind (run row27686Orientation.signs 32 0x21a52165a27361735263a3826382763286716371826132106387618761758273817376326387763287a186212130321063a8a685857363526152a62186212130321061a5a2738273527381732173a6537653635287a153712130321052738173217387a175a1a3715371)) = box27686_21_gram861_run0 := by decide +kernel

private def box27686_21_gram861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram861_run0.bind (run row27686Orientation.signs 21 0x21a52165a27361735263a3826382763286716371826132106387618761758273817376326387763287a1))).map Grid.toRows)
private def box27686_21_gram861_run32 : Option (Grid 12) := box27686_21_gram861_run32Rows.map Grid.ofRows
private theorem box27686_21_gram861_run32_eq : (box27686_21_gram861_run0.bind (run row27686Orientation.signs 21 0x21a52165a27361735263a3826382763286716371826132106387618761758273817376326387763287a1)) = box27686_21_gram861_run32 := by decide +kernel

private theorem box27686_21_gram861_run : box27686_21_gram859_right.bind (run row27686Orientation.signs 53 0x21a52165a27361735263a3826382763286716371826132106387618761758273817376326387763287a186212130321063a8a685857363526152a62186212130321061a5a2738273527381732173a6537653635287a153712130321052738173217387a175a1a3715371) = box27686_21_gram861_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x21a52165a27361735263a3826382763286716371826132106387618761758273817376326387763287a186212130321063a8a685857363526152a62186212130321061a5a2738273527381732173a6537653635287a153712130321052738173217387a175a1a3715371 box27686_21_gram861_run0_eq (box27686_21_gram861_run32_eq)

def box27686_21_gram861 : Tree 12 := .close 53 0x21a52165a27361735263a3826382763286716371826132106387618761758273817376326387763287a186212130321063a8a685857363526152a62186212130321061a5a2738273527381732173a6537653635287a153712130321052738173217387a175a1a3715371
private theorem box27686_21_gram861_checked : box27686_21_gram861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram859_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram861_run (by decide +kernel)

def box27686_21_gram859 : Tree 12 := .split 30 0x8490321081732173807387a12130321021739830213032102173213032108173217380736372703287a1213032102173213032108173217387a18471 1 7 (-36381919437511) box27686_21_gram860 box27686_21_gram861
private theorem box27686_21_gram859_checked : box27686_21_gram859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram858_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram859_run box27686_21_gram859_left_eq box27686_21_gram859_right_eq box27686_21_gram860_checked box27686_21_gram861_checked

private def box27686_21_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram858_right.bind (run row27686Orientation.signs 14 0x32102173213032108173217387a1213032108173217387a132102173))).map Grid.toRows)
private def box27686_21_gram862_run0 : Option (Grid 12) := box27686_21_gram862_run0Rows.map Grid.ofRows
private theorem box27686_21_gram862_run0_eq : (box27686_21_gram858_right.bind (run row27686Orientation.signs 14 0x32102173213032108173217387a1213032108173217387a132102173)) = box27686_21_gram862_run0 := by decide +kernel

private theorem box27686_21_gram862_run : box27686_21_gram858_right.bind (run row27686Orientation.signs 14 0x32102173213032108173217387a1213032108173217387a132102173) = box27686_21_gram862_run0 :=
  box27686_21_gram862_run0_eq

private def box27686_21_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram862_run0 0 0 1 7 (-36381919437511) false).map Grid.toRows)
private def box27686_21_gram862_left : Option (Grid 12) := box27686_21_gram862_leftRows.map Grid.ofRows
private theorem box27686_21_gram862_left_eq : splitChild? row27686Orientation.signs box27686_21_gram862_run0 0 0 1 7 (-36381919437511) false = box27686_21_gram862_left := by decide +kernel

private def box27686_21_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram862_run0 0 0 1 7 (-36381919437511) true).map Grid.toRows)
private def box27686_21_gram862_right : Option (Grid 12) := box27686_21_gram862_rightRows.map Grid.ofRows
private theorem box27686_21_gram862_right_eq : splitChild? row27686Orientation.signs box27686_21_gram862_run0 0 0 1 7 (-36381919437511) true = box27686_21_gram862_right := by decide +kernel

private def box27686_21_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram862_left.bind (run row27686Orientation.signs 32 0x8193527391738471903132109174978391732173807387a1321081939174978387a18193917321736372984032109174978321737653637287a184713210819391732173765363729840321091748493978321737653637287a140319840321081732173807384a153714371321084a743a7217387a175a1a471a3717031))).map Grid.toRows)
private def box27686_21_gram863_run0 : Option (Grid 12) := box27686_21_gram863_run0Rows.map Grid.ofRows
private theorem box27686_21_gram863_run0_eq : (box27686_21_gram862_left.bind (run row27686Orientation.signs 32 0x8193527391738471903132109174978391732173807387a1321081939174978387a18193917321736372984032109174978321737653637287a184713210819391732173765363729840321091748493978321737653637287a140319840321081732173807384a153714371321084a743a7217387a175a1a471a3717031)) = box27686_21_gram863_run0 := by decide +kernel

private def box27686_21_gram863_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram863_run0.bind (run row27686Orientation.signs 31 0x8193527391738471903132109174978391732173807387a1321081939174978387a18193917321736372984032109174978321737653637287a184713210))).map Grid.toRows)
private def box27686_21_gram863_run32 : Option (Grid 12) := box27686_21_gram863_run32Rows.map Grid.ofRows
private theorem box27686_21_gram863_run32_eq : (box27686_21_gram863_run0.bind (run row27686Orientation.signs 31 0x8193527391738471903132109174978391732173807387a1321081939174978387a18193917321736372984032109174978321737653637287a184713210)) = box27686_21_gram863_run32 := by decide +kernel

private theorem box27686_21_gram863_run : box27686_21_gram862_left.bind (run row27686Orientation.signs 63 0x8193527391738471903132109174978391732173807387a1321081939174978387a18193917321736372984032109174978321737653637287a184713210819391732173765363729840321091748493978321737653637287a140319840321081732173807384a153714371321084a743a7217387a175a1a471a3717031) = box27686_21_gram863_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x8193527391738471903132109174978391732173807387a1321081939174978387a18193917321736372984032109174978321737653637287a184713210819391732173765363729840321091748493978321737653637287a140319840321081732173807384a153714371321084a743a7217387a175a1a471a3717031 box27686_21_gram863_run0_eq (box27686_21_gram863_run32_eq)

private def box27686_21_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram863_run32 0 0 1 10 (82107188418114) false).map Grid.toRows)
private def box27686_21_gram863_left : Option (Grid 12) := box27686_21_gram863_leftRows.map Grid.ofRows
private theorem box27686_21_gram863_left_eq : splitChild? row27686Orientation.signs box27686_21_gram863_run32 0 0 1 10 (82107188418114) false = box27686_21_gram863_left := by decide +kernel

private def box27686_21_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram863_run32 0 0 1 10 (82107188418114) true).map Grid.toRows)
private def box27686_21_gram863_right : Option (Grid 12) := box27686_21_gram863_rightRows.map Grid.ofRows
private theorem box27686_21_gram863_right_eq : splitChild? row27686Orientation.signs box27686_21_gram863_run32 0 0 1 10 (82107188418114) true = box27686_21_gram863_right := by decide +kernel

private def box27686_21_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram863_left.bind (run row27686Orientation.signs 32 0x409898b696a5a974867395738073a6536352763298718471537195419731903163b996b8b39886a59174a983978385735273a653635287a185a175a154a18571a471a3719840))).map Grid.toRows)
private def box27686_21_gram864_run0 : Option (Grid 12) := box27686_21_gram864_run0Rows.map Grid.ofRows
private theorem box27686_21_gram864_run0_eq : (box27686_21_gram863_left.bind (run row27686Orientation.signs 32 0x409898b696a5a974867395738073a6536352763298718471537195419731903163b996b8b39886a59174a983978385735273a653635287a185a175a154a18571a471a3719840)) = box27686_21_gram864_run0 := by decide +kernel

private def box27686_21_gram864_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram864_run0.bind (run row27686Orientation.signs 3 0x409898b696a5))).map Grid.toRows)
private def box27686_21_gram864_run32 : Option (Grid 12) := box27686_21_gram864_run32Rows.map Grid.ofRows
private theorem box27686_21_gram864_run32_eq : (box27686_21_gram864_run0.bind (run row27686Orientation.signs 3 0x409898b696a5)) = box27686_21_gram864_run32 := by decide +kernel

private theorem box27686_21_gram864_run : box27686_21_gram863_left.bind (run row27686Orientation.signs 35 0x409898b696a5a974867395738073a6536352763298718471537195419731903163b996b8b39886a59174a983978385735273a653635287a185a175a154a18571a471a3719840) = box27686_21_gram864_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x409898b696a5a974867395738073a6536352763298718471537195419731903163b996b8b39886a59174a983978385735273a653635287a185a175a154a18571a471a3719840 box27686_21_gram864_run0_eq (box27686_21_gram864_run32_eq)

def box27686_21_gram864 : Tree 12 := .close 35 0x409898b696a5a974867395738073a6536352763298718471537195419731903163b996b8b39886a59174a983978385735273a653635287a185a175a154a18571a471a3719840
private theorem box27686_21_gram864_checked : box27686_21_gram864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram863_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram864_run (by decide +kernel)

private def box27686_21_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram863_right.bind (run row27686Orientation.signs 26 0x826186b961a996b896a586a561a5a685a65363528571537195419840a9749174a983978395738273527387a175a154a1a3719731))).map Grid.toRows)
private def box27686_21_gram865_run0 : Option (Grid 12) := box27686_21_gram865_run0Rows.map Grid.ofRows
private theorem box27686_21_gram865_run0_eq : (box27686_21_gram863_right.bind (run row27686Orientation.signs 26 0x826186b961a996b896a586a561a5a685a65363528571537195419840a9749174a983978395738273527387a175a154a1a3719731)) = box27686_21_gram865_run0 := by decide +kernel

private theorem box27686_21_gram865_run : box27686_21_gram863_right.bind (run row27686Orientation.signs 26 0x826186b961a996b896a586a561a5a685a65363528571537195419840a9749174a983978395738273527387a175a154a1a3719731) = box27686_21_gram865_run0 :=
  box27686_21_gram865_run0_eq

def box27686_21_gram865 : Tree 12 := .close 26 0x826186b961a996b896a586a561a5a685a65363528571537195419840a9749174a983978395738273527387a175a154a1a3719731
private theorem box27686_21_gram865_checked : box27686_21_gram865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram863_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram865_run (by decide +kernel)

def box27686_21_gram863 : Tree 12 := .split 63 0x8193527391738471903132109174978391732173807387a1321081939174978387a18193917321736372984032109174978321737653637287a184713210819391732173765363729840321091748493978321737653637287a140319840321081732173807384a153714371321084a743a7217387a175a1a471a3717031 1 10 (82107188418114) box27686_21_gram864 box27686_21_gram865
private theorem box27686_21_gram863_checked : box27686_21_gram863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram862_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram863_run box27686_21_gram863_left_eq box27686_21_gram863_right_eq box27686_21_gram864_checked box27686_21_gram865_checked

private def box27686_21_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram862_right.bind (run row27686Orientation.signs 23 0x8621321061a582738173a653635287a185712130321052732173537121306320321081732173607275a1a3717031))).map Grid.toRows)
private def box27686_21_gram866_run0 : Option (Grid 12) := box27686_21_gram866_run0Rows.map Grid.ofRows
private theorem box27686_21_gram866_run0_eq : (box27686_21_gram862_right.bind (run row27686Orientation.signs 23 0x8621321061a582738173a653635287a185712130321052732173537121306320321081732173607275a1a3717031)) = box27686_21_gram866_run0 := by decide +kernel

private theorem box27686_21_gram866_run : box27686_21_gram862_right.bind (run row27686Orientation.signs 23 0x8621321061a582738173a653635287a185712130321052732173537121306320321081732173607275a1a3717031) = box27686_21_gram866_run0 :=
  box27686_21_gram866_run0_eq

private def box27686_21_gram866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram866_run0 0 0 1 10 (82107188418114) false).map Grid.toRows)
private def box27686_21_gram866_left : Option (Grid 12) := box27686_21_gram866_leftRows.map Grid.ofRows
private theorem box27686_21_gram866_left_eq : splitChild? row27686Orientation.signs box27686_21_gram866_run0 0 0 1 10 (82107188418114) false = box27686_21_gram866_left := by decide +kernel

private def box27686_21_gram866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram866_run0 0 0 1 10 (82107188418114) true).map Grid.toRows)
private def box27686_21_gram866_right : Option (Grid 12) := box27686_21_gram866_rightRows.map Grid.ofRows
private theorem box27686_21_gram866_right_eq : splitChild? row27686Orientation.signs box27686_21_gram866_run0 0 0 1 10 (82107188418114) true = box27686_21_gram866_right := by decide +kernel

private def box27686_21_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram866_left.bind (run row27686Orientation.signs 26 0x8562865285a152868265867385738273527381736352763287a185a1537163a8a685857352738173a653765387a185a175a1a371))).map Grid.toRows)
private def box27686_21_gram867_run0 : Option (Grid 12) := box27686_21_gram867_run0Rows.map Grid.ofRows
private theorem box27686_21_gram867_run0_eq : (box27686_21_gram866_left.bind (run row27686Orientation.signs 26 0x8562865285a152868265867385738273527381736352763287a185a1537163a8a685857352738173a653765387a185a175a1a371)) = box27686_21_gram867_run0 := by decide +kernel

private theorem box27686_21_gram867_run : box27686_21_gram866_left.bind (run row27686Orientation.signs 26 0x8562865285a152868265867385738273527381736352763287a185a1537163a8a685857352738173a653765387a185a175a1a371) = box27686_21_gram867_run0 :=
  box27686_21_gram867_run0_eq

def box27686_21_gram867 : Tree 12 := .close 26 0x8562865285a152868265867385738273527381736352763287a185a1537163a8a685857352738173a653765387a185a175a1a371
private theorem box27686_21_gram867_checked : box27686_21_gram867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram866_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram867_run (by decide +kernel)

private def box27686_21_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram866_right.bind (run row27686Orientation.signs 32 0x528685768273763287a18671857176216387617581736352763287a18671762163a861a5a685857352738173a653635287a153718621827352738173765387a175a1))).map Grid.toRows)
private def box27686_21_gram868_run0 : Option (Grid 12) := box27686_21_gram868_run0Rows.map Grid.ofRows
private theorem box27686_21_gram868_run0_eq : (box27686_21_gram866_right.bind (run row27686Orientation.signs 32 0x528685768273763287a18671857176216387617581736352763287a18671762163a861a5a685857352738173a653635287a153718621827352738173765387a175a1)) = box27686_21_gram868_run0 := by decide +kernel

private def box27686_21_gram868_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram868_run0.bind (run row27686Orientation.signs 1 0x5286))).map Grid.toRows)
private def box27686_21_gram868_run32 : Option (Grid 12) := box27686_21_gram868_run32Rows.map Grid.ofRows
private theorem box27686_21_gram868_run32_eq : (box27686_21_gram868_run0.bind (run row27686Orientation.signs 1 0x5286)) = box27686_21_gram868_run32 := by decide +kernel

private theorem box27686_21_gram868_run : box27686_21_gram866_right.bind (run row27686Orientation.signs 33 0x528685768273763287a18671857176216387617581736352763287a18671762163a861a5a685857352738173a653635287a153718621827352738173765387a175a1) = box27686_21_gram868_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x528685768273763287a18671857176216387617581736352763287a18671762163a861a5a685857352738173a653635287a153718621827352738173765387a175a1 box27686_21_gram868_run0_eq (box27686_21_gram868_run32_eq)

def box27686_21_gram868 : Tree 12 := .close 33 0x528685768273763287a18671857176216387617581736352763287a18671762163a861a5a685857352738173a653635287a153718621827352738173765387a175a1
private theorem box27686_21_gram868_checked : box27686_21_gram868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram866_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram868_run (by decide +kernel)

def box27686_21_gram866 : Tree 12 := .split 23 0x8621321061a582738173a653635287a185712130321052732173537121306320321081732173607275a1a3717031 1 10 (82107188418114) box27686_21_gram867 box27686_21_gram868
private theorem box27686_21_gram866_checked : box27686_21_gram866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram862_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram866_run box27686_21_gram866_left_eq box27686_21_gram866_right_eq box27686_21_gram867_checked box27686_21_gram868_checked

def box27686_21_gram862 : Tree 12 := .split 14 0x32102173213032108173217387a1213032108173217387a132102173 1 7 (-36381919437511) box27686_21_gram863 box27686_21_gram866
private theorem box27686_21_gram862_checked : box27686_21_gram862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram858_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram862_run box27686_21_gram862_left_eq box27686_21_gram862_right_eq box27686_21_gram863_checked box27686_21_gram866_checked

def box27686_21_gram858 : Tree 12 := .split 4 0x321075a121303210 3 7 (53600824158824) box27686_21_gram859 box27686_21_gram862
theorem box27686_21_gram858_checked : box27686_21_gram858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram857_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram858_run box27686_21_gram858_left_eq box27686_21_gram858_right_eq box27686_21_gram859_checked box27686_21_gram862_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
