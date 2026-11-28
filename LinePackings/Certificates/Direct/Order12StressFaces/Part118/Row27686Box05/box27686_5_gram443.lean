module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_5_gram443_run : box27686_5_gram431_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram431_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram431_right

private def box27686_5_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram431_right 0 0 3 7 (35635783033026) false).map Grid.toRows)
private def box27686_5_gram443_left : Option (Grid 12) := box27686_5_gram443_leftRows.map Grid.ofRows
private theorem box27686_5_gram443_left_eq : splitChild? row27686Orientation.signs box27686_5_gram431_right 0 0 3 7 (35635783033026) false = box27686_5_gram443_left := by decide +kernel

private def box27686_5_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram431_right 0 0 3 7 (35635783033026) true).map Grid.toRows)
private def box27686_5_gram443_right : Option (Grid 12) := box27686_5_gram443_rightRows.map Grid.ofRows
private theorem box27686_5_gram443_right_eq : splitChild? row27686Orientation.signs box27686_5_gram431_right 0 0 3 7 (35635783033026) true = box27686_5_gram443_right := by decide +kernel

private def box27686_5_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram443_left.bind (run row27686Orientation.signs 11 0x21737032213032102173213032102173213032102173))).map Grid.toRows)
private def box27686_5_gram444_run0 : Option (Grid 12) := box27686_5_gram444_run0Rows.map Grid.ofRows
private theorem box27686_5_gram444_run0_eq : (box27686_5_gram443_left.bind (run row27686Orientation.signs 11 0x21737032213032102173213032102173213032102173)) = box27686_5_gram444_run0 := by decide +kernel

private theorem box27686_5_gram444_run : box27686_5_gram443_left.bind (run row27686Orientation.signs 11 0x21737032213032102173213032102173213032102173) = box27686_5_gram444_run0 :=
  box27686_5_gram444_run0_eq

private def box27686_5_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram444_run0 0 0 1 10 (87017731008459) false).map Grid.toRows)
private def box27686_5_gram444_left : Option (Grid 12) := box27686_5_gram444_leftRows.map Grid.ofRows
private theorem box27686_5_gram444_left_eq : splitChild? row27686Orientation.signs box27686_5_gram444_run0 0 0 1 10 (87017731008459) false = box27686_5_gram444_left := by decide +kernel

private def box27686_5_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram444_run0 0 0 1 10 (87017731008459) true).map Grid.toRows)
private def box27686_5_gram444_right : Option (Grid 12) := box27686_5_gram444_rightRows.map Grid.ofRows
private theorem box27686_5_gram444_right_eq : splitChild? row27686Orientation.signs box27686_5_gram444_run0 0 0 1 10 (87017731008459) true = box27686_5_gram444_right := by decide +kernel

private def box27686_5_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram444_left.bind (run row27686Orientation.signs 20 0x98308173807387a18173637287a175a1703132108173713287a1213032108173217387a121303210))).map Grid.toRows)
private def box27686_5_gram445_run0 : Option (Grid 12) := box27686_5_gram445_run0Rows.map Grid.ofRows
private theorem box27686_5_gram445_run0_eq : (box27686_5_gram444_left.bind (run row27686Orientation.signs 20 0x98308173807387a18173637287a175a1703132108173713287a1213032108173217387a121303210)) = box27686_5_gram445_run0 := by decide +kernel

private theorem box27686_5_gram445_run : box27686_5_gram444_left.bind (run row27686Orientation.signs 20 0x98308173807387a18173637287a175a1703132108173713287a1213032108173217387a121303210) = box27686_5_gram445_run0 :=
  box27686_5_gram445_run0_eq

private def box27686_5_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram445_run0 0 0 1 7 (-41626912653651) false).map Grid.toRows)
private def box27686_5_gram445_left : Option (Grid 12) := box27686_5_gram445_leftRows.map Grid.ofRows
private theorem box27686_5_gram445_left_eq : splitChild? row27686Orientation.signs box27686_5_gram445_run0 0 0 1 7 (-41626912653651) false = box27686_5_gram445_left := by decide +kernel

private def box27686_5_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram445_run0 0 0 1 7 (-41626912653651) true).map Grid.toRows)
private def box27686_5_gram445_right : Option (Grid 12) := box27686_5_gram445_rightRows.map Grid.ofRows
private theorem box27686_5_gram445_right_eq : splitChild? row27686Orientation.signs box27686_5_gram445_run0 0 0 1 7 (-41626912653651) true = box27686_5_gram445_right := by decide +kernel

private def box27686_5_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram445_left.bind (run row27686Orientation.signs 32 0x817676a5a695a68561757194a9748193a67395739173763287a196a175a1a391a9819781a481a9719571a4719731849081909180981063b996b8b39886a5a685719480949084987495749174978385738073a65386536352615287a14081857184715371974184909180981084a79174978352738173807387a175a1a4718471a37153717031))).map Grid.toRows)
private def box27686_5_gram446_run0 : Option (Grid 12) := box27686_5_gram446_run0Rows.map Grid.ofRows
private theorem box27686_5_gram446_run0_eq : (box27686_5_gram445_left.bind (run row27686Orientation.signs 32 0x817676a5a695a68561757194a9748193a67395739173763287a196a175a1a391a9819781a481a9719571a4719731849081909180981063b996b8b39886a5a685719480949084987495749174978385738073a65386536352615287a14081857184715371974184909180981084a79174978352738173807387a175a1a4718471a37153717031)) = box27686_5_gram446_run0 := by decide +kernel

private def box27686_5_gram446_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram446_run0.bind (run row27686Orientation.signs 32 0x817676a5a695a68561757194a9748193a67395739173763287a196a175a1a391a9819781a481a9719571a4719731849081909180981063b996b8b39886a5a685719480949084))).map Grid.toRows)
private def box27686_5_gram446_run32 : Option (Grid 12) := box27686_5_gram446_run32Rows.map Grid.ofRows
private theorem box27686_5_gram446_run32_eq : (box27686_5_gram446_run0.bind (run row27686Orientation.signs 32 0x817676a5a695a68561757194a9748193a67395739173763287a196a175a1a391a9819781a481a9719571a4719731849081909180981063b996b8b39886a5a685719480949084)) = box27686_5_gram446_run32 := by decide +kernel

private def box27686_5_gram446_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram446_run32.bind (run row27686Orientation.signs 3 0x817676a5a695))).map Grid.toRows)
private def box27686_5_gram446_run64 : Option (Grid 12) := box27686_5_gram446_run64Rows.map Grid.ofRows
private theorem box27686_5_gram446_run64_eq : (box27686_5_gram446_run32.bind (run row27686Orientation.signs 3 0x817676a5a695)) = box27686_5_gram446_run64 := by decide +kernel

private theorem box27686_5_gram446_run : box27686_5_gram445_left.bind (run row27686Orientation.signs 67 0x817676a5a695a68561757194a9748193a67395739173763287a196a175a1a391a9819781a481a9719571a4719731849081909180981063b996b8b39886a5a685719480949084987495749174978385738073a65386536352615287a14081857184715371974184909180981084a79174978352738173807387a175a1a4718471a37153717031) = box27686_5_gram446_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x817676a5a695a68561757194a9748193a67395739173763287a196a175a1a391a9819781a481a9719571a4719731849081909180981063b996b8b39886a5a685719480949084987495749174978385738073a65386536352615287a14081857184715371974184909180981084a79174978352738173807387a175a1a4718471a37153717031 box27686_5_gram446_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x817676a5a695a68561757194a9748193a67395739173763287a196a175a1a391a9819781a481a9719571a4719731849081909180981063b996b8b39886a5a685719480949084 box27686_5_gram446_run32_eq (box27686_5_gram446_run64_eq))

def box27686_5_gram446 : Tree 12 := .close 67 0x817676a5a695a68561757194a9748193a67395739173763287a196a175a1a391a9819781a481a9719571a4719731849081909180981063b996b8b39886a5a685719480949084987495749174978385738073a65386536352615287a14081857184715371974184909180981084a79174978352738173807387a175a1a4718471a37153717031
private theorem box27686_5_gram446_checked : box27686_5_gram446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram445_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram446_run (by decide +kernel)

private def box27686_5_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram445_right.bind (run row27686Orientation.signs 12 0x21655273618275a1827186212130321082738173217387a1))).map Grid.toRows)
private def box27686_5_gram447_run0 : Option (Grid 12) := box27686_5_gram447_run0Rows.map Grid.ofRows
private theorem box27686_5_gram447_run0_eq : (box27686_5_gram445_right.bind (run row27686Orientation.signs 12 0x21655273618275a1827186212130321082738173217387a1)) = box27686_5_gram447_run0 := by decide +kernel

private theorem box27686_5_gram447_run : box27686_5_gram445_right.bind (run row27686Orientation.signs 12 0x21655273618275a1827186212130321082738173217387a1) = box27686_5_gram447_run0 :=
  box27686_5_gram447_run0_eq

def box27686_5_gram447 : Tree 12 := .close 12 0x21655273618275a1827186212130321082738173217387a1
private theorem box27686_5_gram447_checked : box27686_5_gram447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram445_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram447_run (by decide +kernel)

def box27686_5_gram445 : Tree 12 := .split 20 0x98308173807387a18173637287a175a1703132108173713287a1213032108173217387a121303210 1 7 (-41626912653651) box27686_5_gram446 box27686_5_gram447
private theorem box27686_5_gram445_checked : box27686_5_gram445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram444_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram445_run box27686_5_gram445_left_eq box27686_5_gram445_right_eq box27686_5_gram446_checked box27686_5_gram447_checked

private def box27686_5_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram444_right.bind (run row27686Orientation.signs 24 0x817387a1817387a1817387a15273817387a175a15371321081736372713287a175a12130321087a32173a37121303210))).map Grid.toRows)
private def box27686_5_gram448_run0 : Option (Grid 12) := box27686_5_gram448_run0Rows.map Grid.ofRows
private theorem box27686_5_gram448_run0_eq : (box27686_5_gram444_right.bind (run row27686Orientation.signs 24 0x817387a1817387a1817387a15273817387a175a15371321081736372713287a175a12130321087a32173a37121303210)) = box27686_5_gram448_run0 := by decide +kernel

private theorem box27686_5_gram448_run : box27686_5_gram444_right.bind (run row27686Orientation.signs 24 0x817387a1817387a1817387a15273817387a175a15371321081736372713287a175a12130321087a32173a37121303210) = box27686_5_gram448_run0 :=
  box27686_5_gram448_run0_eq

private def box27686_5_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram448_run0 0 0 1 7 (-41626912653651) false).map Grid.toRows)
private def box27686_5_gram448_left : Option (Grid 12) := box27686_5_gram448_leftRows.map Grid.ofRows
private theorem box27686_5_gram448_left_eq : splitChild? row27686Orientation.signs box27686_5_gram448_run0 0 0 1 7 (-41626912653651) false = box27686_5_gram448_left := by decide +kernel

private def box27686_5_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram448_run0 0 0 1 7 (-41626912653651) true).map Grid.toRows)
private def box27686_5_gram448_right : Option (Grid 12) := box27686_5_gram448_rightRows.map Grid.ofRows
private theorem box27686_5_gram448_right_eq : splitChild? row27686Orientation.signs box27686_5_gram448_run0 0 0 1 7 (-41626912653651) true = box27686_5_gram448_right := by decide +kernel

private def box27686_5_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram448_left.bind (run row27686Orientation.signs 32 0x98b696a586a5a9748573956287a196a1a691a98195719731a621984096b861a5a9749574927491748493978391738173807387a184a180919731a6218621981061a59174a9839783827381738073843287a1973142314031a621984061a58493527381738073a65391436352843287a15371437142314031984043a784a58573a273827352738173807387a175a1a47184715471a371537143717031))).map Grid.toRows)
private def box27686_5_gram449_run0 : Option (Grid 12) := box27686_5_gram449_run0Rows.map Grid.ofRows
private theorem box27686_5_gram449_run0_eq : (box27686_5_gram448_left.bind (run row27686Orientation.signs 32 0x98b696a586a5a9748573956287a196a1a691a98195719731a621984096b861a5a9749574927491748493978391738173807387a184a180919731a6218621981061a59174a9839783827381738073843287a1973142314031a621984061a58493527381738073a65391436352843287a15371437142314031984043a784a58573a273827352738173807387a175a1a47184715471a371537143717031)) = box27686_5_gram449_run0 := by decide +kernel

private def box27686_5_gram449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram449_run0.bind (run row27686Orientation.signs 32 0x98b696a586a5a9748573956287a196a1a691a98195719731a621984096b861a5a9749574927491748493978391738173807387a184a180919731a6218621981061a59174a9839783827381738073843287a1973142314031a6219840))).map Grid.toRows)
private def box27686_5_gram449_run32 : Option (Grid 12) := box27686_5_gram449_run32Rows.map Grid.ofRows
private theorem box27686_5_gram449_run32_eq : (box27686_5_gram449_run0.bind (run row27686Orientation.signs 32 0x98b696a586a5a9748573956287a196a1a691a98195719731a621984096b861a5a9749574927491748493978391738173807387a184a180919731a6218621981061a59174a9839783827381738073843287a1973142314031a6219840)) = box27686_5_gram449_run32 := by decide +kernel

private def box27686_5_gram449_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram449_run32.bind (run row27686Orientation.signs 14 0x98b696a586a5a9748573956287a196a1a691a98195719731a6219840))).map Grid.toRows)
private def box27686_5_gram449_run64 : Option (Grid 12) := box27686_5_gram449_run64Rows.map Grid.ofRows
private theorem box27686_5_gram449_run64_eq : (box27686_5_gram449_run32.bind (run row27686Orientation.signs 14 0x98b696a586a5a9748573956287a196a1a691a98195719731a6219840)) = box27686_5_gram449_run64 := by decide +kernel

private theorem box27686_5_gram449_run : box27686_5_gram448_left.bind (run row27686Orientation.signs 78 0x98b696a586a5a9748573956287a196a1a691a98195719731a621984096b861a5a9749574927491748493978391738173807387a184a180919731a6218621981061a59174a9839783827381738073843287a1973142314031a621984061a58493527381738073a65391436352843287a15371437142314031984043a784a58573a273827352738173807387a175a1a47184715471a371537143717031) = box27686_5_gram449_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x98b696a586a5a9748573956287a196a1a691a98195719731a621984096b861a5a9749574927491748493978391738173807387a184a180919731a6218621981061a59174a9839783827381738073843287a1973142314031a621984061a58493527381738073a65391436352843287a15371437142314031984043a784a58573a273827352738173807387a175a1a47184715471a371537143717031 box27686_5_gram449_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x98b696a586a5a9748573956287a196a1a691a98195719731a621984096b861a5a9749574927491748493978391738173807387a184a180919731a6218621981061a59174a9839783827381738073843287a1973142314031a6219840 box27686_5_gram449_run32_eq (box27686_5_gram449_run64_eq))

def box27686_5_gram449 : Tree 12 := .close 78 0x98b696a586a5a9748573956287a196a1a691a98195719731a621984096b861a5a9749574927491748493978391738173807387a184a180919731a6218621981061a59174a9839783827381738073843287a1973142314031a621984061a58493527381738073a65391436352843287a15371437142314031984043a784a58573a273827352738173807387a175a1a47184715471a371537143717031
private theorem box27686_5_gram449_checked : box27686_5_gram449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram448_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram449_run (by decide +kernel)

private def box27686_5_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram448_right.bind (run row27686Orientation.signs 31 0x218681766175827387a175a1867182618621762173212130321061a5827381732173713287a1a62173212130321061a5a27381732173a6536352a3715371))).map Grid.toRows)
private def box27686_5_gram450_run0 : Option (Grid 12) := box27686_5_gram450_run0Rows.map Grid.ofRows
private theorem box27686_5_gram450_run0_eq : (box27686_5_gram448_right.bind (run row27686Orientation.signs 31 0x218681766175827387a175a1867182618621762173212130321061a5827381732173713287a1a62173212130321061a5a27381732173a6536352a3715371)) = box27686_5_gram450_run0 := by decide +kernel

private theorem box27686_5_gram450_run : box27686_5_gram448_right.bind (run row27686Orientation.signs 31 0x218681766175827387a175a1867182618621762173212130321061a5827381732173713287a1a62173212130321061a5a27381732173a6536352a3715371) = box27686_5_gram450_run0 :=
  box27686_5_gram450_run0_eq

def box27686_5_gram450 : Tree 12 := .close 31 0x218681766175827387a175a1867182618621762173212130321061a5827381732173713287a1a62173212130321061a5a27381732173a6536352a3715371
private theorem box27686_5_gram450_checked : box27686_5_gram450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram448_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram450_run (by decide +kernel)

def box27686_5_gram448 : Tree 12 := .split 24 0x817387a1817387a1817387a15273817387a175a15371321081736372713287a175a12130321087a32173a37121303210 1 7 (-41626912653651) box27686_5_gram449 box27686_5_gram450
private theorem box27686_5_gram448_checked : box27686_5_gram448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram444_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram448_run box27686_5_gram448_left_eq box27686_5_gram448_right_eq box27686_5_gram449_checked box27686_5_gram450_checked

def box27686_5_gram444 : Tree 12 := .split 11 0x21737032213032102173213032102173213032102173 1 10 (87017731008459) box27686_5_gram445 box27686_5_gram448
private theorem box27686_5_gram444_checked : box27686_5_gram444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram443_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram444_run box27686_5_gram444_left_eq box27686_5_gram444_right_eq box27686_5_gram445_checked box27686_5_gram448_checked

private def box27686_5_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram443_right.bind (run row27686Orientation.signs 6 0x21733210a2732173a3713270))).map Grid.toRows)
private def box27686_5_gram451_run0 : Option (Grid 12) := box27686_5_gram451_run0Rows.map Grid.ofRows
private theorem box27686_5_gram451_run0_eq : (box27686_5_gram443_right.bind (run row27686Orientation.signs 6 0x21733210a2732173a3713270)) = box27686_5_gram451_run0 := by decide +kernel

private theorem box27686_5_gram451_run : box27686_5_gram443_right.bind (run row27686Orientation.signs 6 0x21733210a2732173a3713270) = box27686_5_gram451_run0 :=
  box27686_5_gram451_run0_eq

private def box27686_5_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram451_run0 0 0 1 7 (-39866347068119) false).map Grid.toRows)
private def box27686_5_gram451_left : Option (Grid 12) := box27686_5_gram451_leftRows.map Grid.ofRows
private theorem box27686_5_gram451_left_eq : splitChild? row27686Orientation.signs box27686_5_gram451_run0 0 0 1 7 (-39866347068119) false = box27686_5_gram451_left := by decide +kernel

private def box27686_5_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram451_run0 0 0 1 7 (-39866347068119) true).map Grid.toRows)
private def box27686_5_gram451_right : Option (Grid 12) := box27686_5_gram451_rightRows.map Grid.ofRows
private theorem box27686_5_gram451_right_eq : splitChild? row27686Orientation.signs box27686_5_gram451_run0 0 0 1 7 (-39866347068119) true = box27686_5_gram451_right := by decide +kernel

private def box27686_5_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram451_left.bind (run row27686Orientation.signs 4 0x8471437170312130))).map Grid.toRows)
private def box27686_5_gram452_run0 : Option (Grid 12) := box27686_5_gram452_run0Rows.map Grid.ofRows
private theorem box27686_5_gram452_run0_eq : (box27686_5_gram451_left.bind (run row27686Orientation.signs 4 0x8471437170312130)) = box27686_5_gram452_run0 := by decide +kernel

private theorem box27686_5_gram452_run : box27686_5_gram451_left.bind (run row27686Orientation.signs 4 0x8471437170312130) = box27686_5_gram452_run0 :=
  box27686_5_gram452_run0_eq

private def box27686_5_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram452_run0 0 0 1 10 (87017731008459) false).map Grid.toRows)
private def box27686_5_gram452_left : Option (Grid 12) := box27686_5_gram452_leftRows.map Grid.ofRows
private theorem box27686_5_gram452_left_eq : splitChild? row27686Orientation.signs box27686_5_gram452_run0 0 0 1 10 (87017731008459) false = box27686_5_gram452_left := by decide +kernel

private def box27686_5_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram452_run0 0 0 1 10 (87017731008459) true).map Grid.toRows)
private def box27686_5_gram452_right : Option (Grid 12) := box27686_5_gram452_rightRows.map Grid.ofRows
private theorem box27686_5_gram452_right_eq : splitChild? row27686Orientation.signs box27686_5_gram452_run0 0 0 1 10 (87017731008459) true = box27686_5_gram452_right := by decide +kernel

private def box27686_5_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram452_left.bind (run row27686Orientation.signs 32 0x719881a7718498749174978387a18471874197318490981071949174819397839173807387a1809184719031403198109174819397839173807387a184a143918091a48184909180981084a7917497838173807387a1984084a78173807387a1a471))).map Grid.toRows)
private def box27686_5_gram453_run0 : Option (Grid 12) := box27686_5_gram453_run0Rows.map Grid.ofRows
private theorem box27686_5_gram453_run0_eq : (box27686_5_gram452_left.bind (run row27686Orientation.signs 32 0x719881a7718498749174978387a18471874197318490981071949174819397839173807387a1809184719031403198109174819397839173807387a184a143918091a48184909180981084a7917497838173807387a1984084a78173807387a1a471)) = box27686_5_gram453_run0 := by decide +kernel

private def box27686_5_gram453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram453_run0.bind (run row27686Orientation.signs 17 0x719881a7718498749174978387a18471874197318490981071949174819397839173))).map Grid.toRows)
private def box27686_5_gram453_run32 : Option (Grid 12) := box27686_5_gram453_run32Rows.map Grid.ofRows
private theorem box27686_5_gram453_run32_eq : (box27686_5_gram453_run0.bind (run row27686Orientation.signs 17 0x719881a7718498749174978387a18471874197318490981071949174819397839173)) = box27686_5_gram453_run32 := by decide +kernel

private theorem box27686_5_gram453_run : box27686_5_gram452_left.bind (run row27686Orientation.signs 49 0x719881a7718498749174978387a18471874197318490981071949174819397839173807387a1809184719031403198109174819397839173807387a184a143918091a48184909180981084a7917497838173807387a1984084a78173807387a1a471) = box27686_5_gram453_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x719881a7718498749174978387a18471874197318490981071949174819397839173807387a1809184719031403198109174819397839173807387a184a143918091a48184909180981084a7917497838173807387a1984084a78173807387a1a471 box27686_5_gram453_run0_eq (box27686_5_gram453_run32_eq)

def box27686_5_gram453 : Tree 12 := .close 49 0x719881a7718498749174978387a18471874197318490981071949174819397839173807387a1809184719031403198109174819397839173807387a184a143918091a48184909180981084a7917497838173807387a1984084a78173807387a1a471
private theorem box27686_5_gram453_checked : box27686_5_gram453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram452_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram453_run (by decide +kernel)

private def box27686_5_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram452_right.bind (run row27686Orientation.signs 10 0x98408473807387a1437143a787a375a1a471a371))).map Grid.toRows)
private def box27686_5_gram454_run0 : Option (Grid 12) := box27686_5_gram454_run0Rows.map Grid.ofRows
private theorem box27686_5_gram454_run0_eq : (box27686_5_gram452_right.bind (run row27686Orientation.signs 10 0x98408473807387a1437143a787a375a1a471a371)) = box27686_5_gram454_run0 := by decide +kernel

private theorem box27686_5_gram454_run : box27686_5_gram452_right.bind (run row27686Orientation.signs 10 0x98408473807387a1437143a787a375a1a471a371) = box27686_5_gram454_run0 :=
  box27686_5_gram454_run0_eq

private def box27686_5_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram454_run0 0 0 3 7 (47725812163475) false).map Grid.toRows)
private def box27686_5_gram454_left : Option (Grid 12) := box27686_5_gram454_leftRows.map Grid.ofRows
private theorem box27686_5_gram454_left_eq : splitChild? row27686Orientation.signs box27686_5_gram454_run0 0 0 3 7 (47725812163475) false = box27686_5_gram454_left := by decide +kernel

private def box27686_5_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram454_run0 0 0 3 7 (47725812163475) true).map Grid.toRows)
private def box27686_5_gram454_right : Option (Grid 12) := box27686_5_gram454_rightRows.map Grid.ofRows
private theorem box27686_5_gram454_right_eq : splitChild? row27686Orientation.signs box27686_5_gram454_run0 0 0 3 7 (47725812163475) true = box27686_5_gram454_right := by decide +kernel

private def box27686_5_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram454_left.bind (run row27686Orientation.signs 32 0x91766175763263b996b8b3988621823021309810321086a561a5819385738273917321738073a653635287a180918741973184902130981032109174849381939783527391732173807387a180919031213098103210917497839173817321738073637287a121309810321091749783817321737653637287a1403198402130321084938473817321738073a371537143717031))).map Grid.toRows)
private def box27686_5_gram455_run0 : Option (Grid 12) := box27686_5_gram455_run0Rows.map Grid.ofRows
private theorem box27686_5_gram455_run0_eq : (box27686_5_gram454_left.bind (run row27686Orientation.signs 32 0x91766175763263b996b8b3988621823021309810321086a561a5819385738273917321738073a653635287a180918741973184902130981032109174849381939783527391732173807387a180919031213098103210917497839173817321738073637287a121309810321091749783817321737653637287a1403198402130321084938473817321738073a371537143717031)) = box27686_5_gram455_run0 := by decide +kernel

private def box27686_5_gram455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram455_run0.bind (run row27686Orientation.signs 32 0x91766175763263b996b8b3988621823021309810321086a561a5819385738273917321738073a653635287a180918741973184902130981032109174849381939783527391732173807387a18091903121309810))).map Grid.toRows)
private def box27686_5_gram455_run32 : Option (Grid 12) := box27686_5_gram455_run32Rows.map Grid.ofRows
private theorem box27686_5_gram455_run32_eq : (box27686_5_gram455_run0.bind (run row27686Orientation.signs 32 0x91766175763263b996b8b3988621823021309810321086a561a5819385738273917321738073a653635287a180918741973184902130981032109174849381939783527391732173807387a18091903121309810)) = box27686_5_gram455_run32 := by decide +kernel

private def box27686_5_gram455_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram455_run32.bind (run row27686Orientation.signs 10 0x91766175763263b996b8b3988621823021309810))).map Grid.toRows)
private def box27686_5_gram455_run64 : Option (Grid 12) := box27686_5_gram455_run64Rows.map Grid.ofRows
private theorem box27686_5_gram455_run64_eq : (box27686_5_gram455_run32.bind (run row27686Orientation.signs 10 0x91766175763263b996b8b3988621823021309810)) = box27686_5_gram455_run64 := by decide +kernel

private theorem box27686_5_gram455_run : box27686_5_gram454_left.bind (run row27686Orientation.signs 74 0x91766175763263b996b8b3988621823021309810321086a561a5819385738273917321738073a653635287a180918741973184902130981032109174849381939783527391732173807387a180919031213098103210917497839173817321738073637287a121309810321091749783817321737653637287a1403198402130321084938473817321738073a371537143717031) = box27686_5_gram455_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x91766175763263b996b8b3988621823021309810321086a561a5819385738273917321738073a653635287a180918741973184902130981032109174849381939783527391732173807387a180919031213098103210917497839173817321738073637287a121309810321091749783817321737653637287a1403198402130321084938473817321738073a371537143717031 box27686_5_gram455_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x91766175763263b996b8b3988621823021309810321086a561a5819385738273917321738073a653635287a180918741973184902130981032109174849381939783527391732173807387a18091903121309810 box27686_5_gram455_run32_eq (box27686_5_gram455_run64_eq))

def box27686_5_gram455 : Tree 12 := .close 74 0x91766175763263b996b8b3988621823021309810321086a561a5819385738273917321738073a653635287a180918741973184902130981032109174849381939783527391732173807387a180919031213098103210917497839173817321738073637287a121309810321091749783817321737653637287a1403198402130321084938473817321738073a371537143717031
private theorem box27686_5_gram455_checked : box27686_5_gram455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram454_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram455_run (by decide +kernel)

private def box27686_5_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram454_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b75375a1b781537187418490b398b198819398103210b79471949174b193978391732173807387a180918471874190318490213098103210b398917481939783847391732173807387a180919031981032109174819397839173807387a1809198109174819397839173807387a19810917497838173807387a140319840849384738173807343717031))).map Grid.toRows)
private def box27686_5_gram456_run0 : Option (Grid 12) := box27686_5_gram456_run0Rows.map Grid.ofRows
private theorem box27686_5_gram456_run0_eq : (box27686_5_gram454_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b75375a1b781537187418490b398b198819398103210b79471949174b193978391732173807387a180918471874190318490213098103210b398917481939783847391732173807387a180919031981032109174819397839173807387a1809198109174819397839173807387a19810917497838173807387a140319840849384738173807343717031)) = box27686_5_gram456_run0 := by decide +kernel

private def box27686_5_gram456_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram456_run0.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b75375a1b781537187418490b398b198819398103210b79471949174b193978391732173807387a180918471874190318490213098103210b398917481939783847391732173807387a1))).map Grid.toRows)
private def box27686_5_gram456_run32 : Option (Grid 12) := box27686_5_gram456_run32Rows.map Grid.ofRows
private theorem box27686_5_gram456_run32_eq : (box27686_5_gram456_run0.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b75375a1b781537187418490b398b198819398103210b79471949174b193978391732173807387a180918471874190318490213098103210b398917481939783847391732173807387a1)) = box27686_5_gram456_run32 := by decide +kernel

private def box27686_5_gram456_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram456_run32.bind (run row27686Orientation.signs 9 0x52b6b573b2735273b75375a1b78153718741))).map Grid.toRows)
private def box27686_5_gram456_run64 : Option (Grid 12) := box27686_5_gram456_run64Rows.map Grid.ofRows
private theorem box27686_5_gram456_run64_eq : (box27686_5_gram456_run32.bind (run row27686Orientation.signs 9 0x52b6b573b2735273b75375a1b78153718741)) = box27686_5_gram456_run64 := by decide +kernel

private theorem box27686_5_gram456_run : box27686_5_gram454_right.bind (run row27686Orientation.signs 73 0x52b6b573b2735273b75375a1b781537187418490b398b198819398103210b79471949174b193978391732173807387a180918471874190318490213098103210b398917481939783847391732173807387a180919031981032109174819397839173807387a1809198109174819397839173807387a19810917497838173807387a140319840849384738173807343717031) = box27686_5_gram456_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x52b6b573b2735273b75375a1b781537187418490b398b198819398103210b79471949174b193978391732173807387a180918471874190318490213098103210b398917481939783847391732173807387a180919031981032109174819397839173807387a1809198109174819397839173807387a19810917497838173807387a140319840849384738173807343717031 box27686_5_gram456_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x52b6b573b2735273b75375a1b781537187418490b398b198819398103210b79471949174b193978391732173807387a180918471874190318490213098103210b398917481939783847391732173807387a1 box27686_5_gram456_run32_eq (box27686_5_gram456_run64_eq))

def box27686_5_gram456 : Tree 12 := .close 73 0x52b6b573b2735273b75375a1b781537187418490b398b198819398103210b79471949174b193978391732173807387a180918471874190318490213098103210b398917481939783847391732173807387a180919031981032109174819397839173807387a1809198109174819397839173807387a19810917497838173807387a140319840849384738173807343717031
private theorem box27686_5_gram456_checked : box27686_5_gram456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram454_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram456_run (by decide +kernel)

def box27686_5_gram454 : Tree 12 := .split 10 0x98408473807387a1437143a787a375a1a471a371 3 7 (47725812163475) box27686_5_gram455 box27686_5_gram456
private theorem box27686_5_gram454_checked : box27686_5_gram454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram452_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram454_run box27686_5_gram454_left_eq box27686_5_gram454_right_eq box27686_5_gram455_checked box27686_5_gram456_checked

def box27686_5_gram452 : Tree 12 := .split 4 0x8471437170312130 1 10 (87017731008459) box27686_5_gram453 box27686_5_gram454
private theorem box27686_5_gram452_checked : box27686_5_gram452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram451_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram452_run box27686_5_gram452_left_eq box27686_5_gram452_right_eq box27686_5_gram453_checked box27686_5_gram454_checked

private def box27686_5_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram451_right.bind (run row27686Orientation.signs 16 0x76533210213032102130321021736372537121303210217375a1703121303210))).map Grid.toRows)
private def box27686_5_gram457_run0 : Option (Grid 12) := box27686_5_gram457_run0Rows.map Grid.ofRows
private theorem box27686_5_gram457_run0_eq : (box27686_5_gram451_right.bind (run row27686Orientation.signs 16 0x76533210213032102130321021736372537121303210217375a1703121303210)) = box27686_5_gram457_run0 := by decide +kernel

private theorem box27686_5_gram457_run : box27686_5_gram451_right.bind (run row27686Orientation.signs 16 0x76533210213032102130321021736372537121303210217375a1703121303210) = box27686_5_gram457_run0 :=
  box27686_5_gram457_run0_eq

private def box27686_5_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram457_run0 0 0 1 10 (87017731008459) false).map Grid.toRows)
private def box27686_5_gram457_left : Option (Grid 12) := box27686_5_gram457_leftRows.map Grid.ofRows
private theorem box27686_5_gram457_left_eq : splitChild? row27686Orientation.signs box27686_5_gram457_run0 0 0 1 10 (87017731008459) false = box27686_5_gram457_left := by decide +kernel

private def box27686_5_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram457_run0 0 0 1 10 (87017731008459) true).map Grid.toRows)
private def box27686_5_gram457_right : Option (Grid 12) := box27686_5_gram457_rightRows.map Grid.ofRows
private theorem box27686_5_gram457_right_eq : splitChild? row27686Orientation.signs box27686_5_gram457_run0 0 0 1 10 (87017731008459) true = box27686_5_gram457_right := by decide +kernel

private def box27686_5_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram457_left.bind (run row27686Orientation.signs 31 0x76327681632163876175763263a8a685857387a18571a621862161a58273817387a1a62161a58173a65376536352537163205273607287a175a1a371a271))).map Grid.toRows)
private def box27686_5_gram458_run0 : Option (Grid 12) := box27686_5_gram458_run0Rows.map Grid.ofRows
private theorem box27686_5_gram458_run0_eq : (box27686_5_gram457_left.bind (run row27686Orientation.signs 31 0x76327681632163876175763263a8a685857387a18571a621862161a58273817387a1a62161a58173a65376536352537163205273607287a175a1a371a271)) = box27686_5_gram458_run0 := by decide +kernel

private theorem box27686_5_gram458_run : box27686_5_gram457_left.bind (run row27686Orientation.signs 31 0x76327681632163876175763263a8a685857387a18571a621862161a58273817387a1a62161a58173a65376536352537163205273607287a175a1a371a271) = box27686_5_gram458_run0 :=
  box27686_5_gram458_run0_eq

def box27686_5_gram458 : Tree 12 := .close 31 0x76327681632163876175763263a8a685857387a18571a621862161a58273817387a1a62161a58173a65376536352537163205273607287a175a1a371a271
private theorem box27686_5_gram458_checked : box27686_5_gram458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram457_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram458_run (by decide +kernel)

private def box27686_5_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram457_right.bind (run row27686Orientation.signs 32 0x21766175716575a37683a38261826372763287a17681867182616387618761a5a27382738173a382873287a17681a67186718261762163a861758273817387a18671a621762161a58173765387a1a62161a58173a653635287a15371a2735273817387a175a1a371))).map Grid.toRows)
private def box27686_5_gram459_run0 : Option (Grid 12) := box27686_5_gram459_run0Rows.map Grid.ofRows
private theorem box27686_5_gram459_run0_eq : (box27686_5_gram457_right.bind (run row27686Orientation.signs 32 0x21766175716575a37683a38261826372763287a17681867182616387618761a5a27382738173a382873287a17681a67186718261762163a861758273817387a18671a621762161a58173765387a1a62161a58173a653635287a15371a2735273817387a175a1a371)) = box27686_5_gram459_run0 := by decide +kernel

private def box27686_5_gram459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram459_run0.bind (run row27686Orientation.signs 20 0x21766175716575a37683a38261826372763287a17681867182616387618761a5a27382738173a382))).map Grid.toRows)
private def box27686_5_gram459_run32 : Option (Grid 12) := box27686_5_gram459_run32Rows.map Grid.ofRows
private theorem box27686_5_gram459_run32_eq : (box27686_5_gram459_run0.bind (run row27686Orientation.signs 20 0x21766175716575a37683a38261826372763287a17681867182616387618761a5a27382738173a382)) = box27686_5_gram459_run32 := by decide +kernel

private theorem box27686_5_gram459_run : box27686_5_gram457_right.bind (run row27686Orientation.signs 52 0x21766175716575a37683a38261826372763287a17681867182616387618761a5a27382738173a382873287a17681a67186718261762163a861758273817387a18671a621762161a58173765387a1a62161a58173a653635287a15371a2735273817387a175a1a371) = box27686_5_gram459_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x21766175716575a37683a38261826372763287a17681867182616387618761a5a27382738173a382873287a17681a67186718261762163a861758273817387a18671a621762161a58173765387a1a62161a58173a653635287a15371a2735273817387a175a1a371 box27686_5_gram459_run0_eq (box27686_5_gram459_run32_eq)

def box27686_5_gram459 : Tree 12 := .close 52 0x21766175716575a37683a38261826372763287a17681867182616387618761a5a27382738173a382873287a17681a67186718261762163a861758273817387a18671a621762161a58173765387a1a62161a58173a653635287a15371a2735273817387a175a1a371
private theorem box27686_5_gram459_checked : box27686_5_gram459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram457_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram459_run (by decide +kernel)

def box27686_5_gram457 : Tree 12 := .split 16 0x76533210213032102130321021736372537121303210217375a1703121303210 1 10 (87017731008459) box27686_5_gram458 box27686_5_gram459
private theorem box27686_5_gram457_checked : box27686_5_gram457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram451_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram457_run box27686_5_gram457_left_eq box27686_5_gram457_right_eq box27686_5_gram458_checked box27686_5_gram459_checked

def box27686_5_gram451 : Tree 12 := .split 6 0x21733210a2732173a3713270 1 7 (-39866347068119) box27686_5_gram452 box27686_5_gram457
private theorem box27686_5_gram451_checked : box27686_5_gram451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram443_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram451_run box27686_5_gram451_left_eq box27686_5_gram451_right_eq box27686_5_gram452_checked box27686_5_gram457_checked

def box27686_5_gram443 : Tree 12 := .split 0 0x0 3 7 (35635783033026) box27686_5_gram444 box27686_5_gram451
theorem box27686_5_gram443_checked : box27686_5_gram443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram431_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram443_run box27686_5_gram443_left_eq box27686_5_gram443_right_eq box27686_5_gram444_checked box27686_5_gram451_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
