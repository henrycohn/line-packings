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
private def box27686_26_gram2001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1989_right.bind (run row27686Orientation.signs 3 0x43a761a5a371))).map Grid.toRows)
private def box27686_26_gram2001_run0 : Option (Grid 12) := box27686_26_gram2001_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2001_run0_eq : (box27686_26_gram1989_right.bind (run row27686Orientation.signs 3 0x43a761a5a371)) = box27686_26_gram2001_run0 := by decide +kernel

private theorem box27686_26_gram2001_run : box27686_26_gram1989_right.bind (run row27686Orientation.signs 3 0x43a761a5a371) = box27686_26_gram2001_run0 :=
  box27686_26_gram2001_run0_eq

private def box27686_26_gram2001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2001_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram2001_left : Option (Grid 12) := box27686_26_gram2001_leftRows.map Grid.ofRows
private theorem box27686_26_gram2001_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2001_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram2001_left := by decide +kernel

private def box27686_26_gram2001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2001_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram2001_right : Option (Grid 12) := box27686_26_gram2001_rightRows.map Grid.ofRows
private theorem box27686_26_gram2001_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2001_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram2001_right := by decide +kernel

private def box27686_26_gram2002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2001_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_26_gram2002_run0 : Option (Grid 12) := box27686_26_gram2002_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2002_run0_eq : (box27686_26_gram2001_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_26_gram2002_run0 := by decide +kernel

private theorem box27686_26_gram2002_run : box27686_26_gram2001_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_26_gram2002_run0 :=
  box27686_26_gram2002_run0_eq

private def box27686_26_gram2002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2002_run0 0 0 3 7 (37794724737578) false).map Grid.toRows)
private def box27686_26_gram2002_left : Option (Grid 12) := box27686_26_gram2002_leftRows.map Grid.ofRows
private theorem box27686_26_gram2002_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2002_run0 0 0 3 7 (37794724737578) false = box27686_26_gram2002_left := by decide +kernel

private def box27686_26_gram2002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2002_run0 0 0 3 7 (37794724737578) true).map Grid.toRows)
private def box27686_26_gram2002_right : Option (Grid 12) := box27686_26_gram2002_rightRows.map Grid.ofRows
private theorem box27686_26_gram2002_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2002_run0 0 0 3 7 (37794724737578) true = box27686_26_gram2002_right := by decide +kernel

private def box27686_26_gram2003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2002_left.bind (run row27686Orientation.signs 32 0x217332102173645032108173217387a15031a940321021735073321064a5217390435471537140312130321043a7a97487a375a32173a073a371537143717031))).map Grid.toRows)
private def box27686_26_gram2003_run0 : Option (Grid 12) := box27686_26_gram2003_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2003_run0_eq : (box27686_26_gram2002_left.bind (run row27686Orientation.signs 32 0x217332102173645032108173217387a15031a940321021735073321064a5217390435471537140312130321043a7a97487a375a32173a073a371537143717031)) = box27686_26_gram2003_run0 := by decide +kernel

private theorem box27686_26_gram2003_run : box27686_26_gram2002_left.bind (run row27686Orientation.signs 32 0x217332102173645032108173217387a15031a940321021735073321064a5217390435471537140312130321043a7a97487a375a32173a073a371537143717031) = box27686_26_gram2003_run0 :=
  box27686_26_gram2003_run0_eq

private def box27686_26_gram2003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2003_run0 0 0 1 10 (135206246471571) false).map Grid.toRows)
private def box27686_26_gram2003_left : Option (Grid 12) := box27686_26_gram2003_leftRows.map Grid.ofRows
private theorem box27686_26_gram2003_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2003_run0 0 0 1 10 (135206246471571) false = box27686_26_gram2003_left := by decide +kernel

private def box27686_26_gram2003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2003_run0 0 0 1 10 (135206246471571) true).map Grid.toRows)
private def box27686_26_gram2003_right : Option (Grid 12) := box27686_26_gram2003_rightRows.map Grid.ofRows
private theorem box27686_26_gram2003_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2003_run0 0 0 1 10 (135206246471571) true = box27686_26_gram2003_right := by decide +kernel

private def box27686_26_gram2004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2003_left.bind (run row27686Orientation.signs 32 0x43966475637596a375a36493a6737563a65376536453a3827632826186b963b996b8b39898b661a596719731a6218621a9409840914086b996b884a798b661a590a38273817321738073635287a19671a05197315031a62186217621a94098409140321084a761a590a3a273827352738173217380735073914387a182a15371a0514031a621a940321043a7617587a390a3a27381732173a073507387a175a154a1a471a37176213210))).map Grid.toRows)
private def box27686_26_gram2004_run0 : Option (Grid 12) := box27686_26_gram2004_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2004_run0_eq : (box27686_26_gram2003_left.bind (run row27686Orientation.signs 32 0x43966475637596a375a36493a6737563a65376536453a3827632826186b963b996b8b39898b661a596719731a6218621a9409840914086b996b884a798b661a590a38273817321738073635287a19671a05197315031a62186217621a94098409140321084a761a590a3a273827352738173217380735073914387a182a15371a0514031a621a940321043a7617587a390a3a27381732173a073507387a175a154a1a471a37176213210)) = box27686_26_gram2004_run0 := by decide +kernel

private def box27686_26_gram2004_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2004_run0.bind (run row27686Orientation.signs 32 0x43966475637596a375a36493a6737563a65376536453a3827632826186b963b996b8b39898b661a596719731a6218621a9409840914086b996b884a798b661a590a38273817321738073635287a19671a05197315031a62186217621a94098409140321084a761a590a3))).map Grid.toRows)
private def box27686_26_gram2004_run32 : Option (Grid 12) := box27686_26_gram2004_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2004_run32_eq : (box27686_26_gram2004_run0.bind (run row27686Orientation.signs 32 0x43966475637596a375a36493a6737563a65376536453a3827632826186b963b996b8b39898b661a596719731a6218621a9409840914086b996b884a798b661a590a38273817321738073635287a19671a05197315031a62186217621a94098409140321084a761a590a3)) = box27686_26_gram2004_run32 := by decide +kernel

private def box27686_26_gram2004_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2004_run32.bind (run row27686Orientation.signs 21 0x43966475637596a375a36493a6737563a65376536453a3827632826186b963b996b8b39898b661a59671))).map Grid.toRows)
private def box27686_26_gram2004_run64 : Option (Grid 12) := box27686_26_gram2004_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2004_run64_eq : (box27686_26_gram2004_run32.bind (run row27686Orientation.signs 21 0x43966475637596a375a36493a6737563a65376536453a3827632826186b963b996b8b39898b661a59671)) = box27686_26_gram2004_run64 := by decide +kernel

private theorem box27686_26_gram2004_run : box27686_26_gram2003_left.bind (run row27686Orientation.signs 85 0x43966475637596a375a36493a6737563a65376536453a3827632826186b963b996b8b39898b661a596719731a6218621a9409840914086b996b884a798b661a590a38273817321738073635287a19671a05197315031a62186217621a94098409140321084a761a590a3a273827352738173217380735073914387a182a15371a0514031a621a940321043a7617587a390a3a27381732173a073507387a175a154a1a471a37176213210) = box27686_26_gram2004_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0x43966475637596a375a36493a6737563a65376536453a3827632826186b963b996b8b39898b661a596719731a6218621a9409840914086b996b884a798b661a590a38273817321738073635287a19671a05197315031a62186217621a94098409140321084a761a590a3a273827352738173217380735073914387a182a15371a0514031a621a940321043a7617587a390a3a27381732173a073507387a175a154a1a471a37176213210 box27686_26_gram2004_run0_eq (run_from_eq row27686Orientation.signs 32 21 0x43966475637596a375a36493a6737563a65376536453a3827632826186b963b996b8b39898b661a596719731a6218621a9409840914086b996b884a798b661a590a38273817321738073635287a19671a05197315031a62186217621a94098409140321084a761a590a3 box27686_26_gram2004_run32_eq (box27686_26_gram2004_run64_eq))

def box27686_26_gram2004 : Tree 12 := .close 85 0x43966475637596a375a36493a6737563a65376536453a3827632826186b963b996b8b39898b661a596719731a6218621a9409840914086b996b884a798b661a590a38273817321738073635287a19671a05197315031a62186217621a94098409140321084a761a590a3a273827352738173217380735073914387a182a15371a0514031a621a940321043a7617587a390a3a27381732173a073507387a175a154a1a471a37176213210
private theorem box27686_26_gram2004_checked : box27686_26_gram2004.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2003_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2004_run (by decide +kernel)

private def box27686_26_gram2005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2003_right.bind (run row27686Orientation.signs 17 0x8621914061a5857382738173914387a1a6216175957487a3a27375a182a1a3717621))).map Grid.toRows)
private def box27686_26_gram2005_run0 : Option (Grid 12) := box27686_26_gram2005_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2005_run0_eq : (box27686_26_gram2003_right.bind (run row27686Orientation.signs 17 0x8621914061a5857382738173914387a1a6216175957487a3a27375a182a1a3717621)) = box27686_26_gram2005_run0 := by decide +kernel

private theorem box27686_26_gram2005_run : box27686_26_gram2003_right.bind (run row27686Orientation.signs 17 0x8621914061a5857382738173914387a1a6216175957487a3a27375a182a1a3717621) = box27686_26_gram2005_run0 :=
  box27686_26_gram2005_run0_eq

private def box27686_26_gram2005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2005_run0 0 0 1 7 (-44578356807120) false).map Grid.toRows)
private def box27686_26_gram2005_left : Option (Grid 12) := box27686_26_gram2005_leftRows.map Grid.ofRows
private theorem box27686_26_gram2005_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2005_run0 0 0 1 7 (-44578356807120) false = box27686_26_gram2005_left := by decide +kernel

private def box27686_26_gram2005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2005_run0 0 0 1 7 (-44578356807120) true).map Grid.toRows)
private def box27686_26_gram2005_right : Option (Grid 12) := box27686_26_gram2005_rightRows.map Grid.ofRows
private theorem box27686_26_gram2005_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2005_run0 0 0 1 7 (-44578356807120) true = box27686_26_gram2005_right := by decide +kernel

private def box27686_26_gram2006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2005_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637598739671867197317621984086b984a798b687a380a381732173a0738073985395439143904375a196719571a4715471a37153714371973170317621))).map Grid.toRows)
private def box27686_26_gram2006_run0 : Option (Grid 12) := box27686_26_gram2006_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2006_run0_eq : (box27686_26_gram2005_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637598739671867197317621984086b984a798b687a380a381732173a0738073985395439143904375a196719571a4715471a37153714371973170317621)) = box27686_26_gram2006_run0 := by decide +kernel

private def box27686_26_gram2006_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2006_run0.bind (run row27686Orientation.signs 2 0x63b8b398))).map Grid.toRows)
private def box27686_26_gram2006_run32 : Option (Grid 12) := box27686_26_gram2006_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2006_run32_eq : (box27686_26_gram2006_run0.bind (run row27686Orientation.signs 2 0x63b8b398)) = box27686_26_gram2006_run32 := by decide +kernel

private theorem box27686_26_gram2006_run : box27686_26_gram2005_left.bind (run row27686Orientation.signs 34 0x63b8b39898b6637598739671867197317621984086b984a798b687a380a381732173a0738073985395439143904375a196719571a4715471a37153714371973170317621) = box27686_26_gram2006_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x63b8b39898b6637598739671867197317621984086b984a798b687a380a381732173a0738073985395439143904375a196719571a4715471a37153714371973170317621 box27686_26_gram2006_run0_eq (box27686_26_gram2006_run32_eq)

def box27686_26_gram2006 : Tree 12 := .close 34 0x63b8b39898b6637598739671867197317621984086b984a798b687a380a381732173a0738073985395439143904375a196719571a4715471a37153714371973170317621
private theorem box27686_26_gram2006_checked : box27686_26_gram2006.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2005_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2006_run (by decide +kernel)

private def box27686_26_gram2007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2005_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b6617590a3985395436052967154715371a05197315031403186217621a9402130321086b998b661758573527381732173a07350739853954391439043607287a175a154a196719571a471a37153714371973170317621))).map Grid.toRows)
private def box27686_26_gram2007_run0 : Option (Grid 12) := box27686_26_gram2007_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2007_run0_eq : (box27686_26_gram2005_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b6617590a3985395436052967154715371a05197315031403186217621a9402130321086b998b661758573527381732173a07350739853954391439043607287a175a154a196719571a471a37153714371973170317621)) = box27686_26_gram2007_run0 := by decide +kernel

private def box27686_26_gram2007_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2007_run0.bind (run row27686Orientation.signs 17 0x6431649063b996b8b39898b6617590a3985395436052967154715371a05197315031))).map Grid.toRows)
private def box27686_26_gram2007_run32 : Option (Grid 12) := box27686_26_gram2007_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2007_run32_eq : (box27686_26_gram2007_run0.bind (run row27686Orientation.signs 17 0x6431649063b996b8b39898b6617590a3985395436052967154715371a05197315031)) = box27686_26_gram2007_run32 := by decide +kernel

private theorem box27686_26_gram2007_run : box27686_26_gram2005_right.bind (run row27686Orientation.signs 49 0x6431649063b996b8b39898b6617590a3985395436052967154715371a05197315031403186217621a9402130321086b998b661758573527381732173a07350739853954391439043607287a175a154a196719571a471a37153714371973170317621) = box27686_26_gram2007_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x6431649063b996b8b39898b6617590a3985395436052967154715371a05197315031403186217621a9402130321086b998b661758573527381732173a07350739853954391439043607287a175a154a196719571a471a37153714371973170317621 box27686_26_gram2007_run0_eq (box27686_26_gram2007_run32_eq)

def box27686_26_gram2007 : Tree 12 := .close 49 0x6431649063b996b8b39898b6617590a3985395436052967154715371a05197315031403186217621a9402130321086b998b661758573527381732173a07350739853954391439043607287a175a154a196719571a471a37153714371973170317621
private theorem box27686_26_gram2007_checked : box27686_26_gram2007.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2005_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2007_run (by decide +kernel)

def box27686_26_gram2005 : Tree 12 := .split 17 0x8621914061a5857382738173914387a1a6216175957487a3a27375a182a1a3717621 1 7 (-44578356807120) box27686_26_gram2006 box27686_26_gram2007
private theorem box27686_26_gram2005_checked : box27686_26_gram2005.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2003_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2005_run box27686_26_gram2005_left_eq box27686_26_gram2005_right_eq box27686_26_gram2006_checked box27686_26_gram2007_checked

def box27686_26_gram2003 : Tree 12 := .split 32 0x217332102173645032108173217387a15031a940321021735073321064a5217390435471537140312130321043a7a97487a375a32173a073a371537143717031 1 10 (135206246471571) box27686_26_gram2004 box27686_26_gram2005
private theorem box27686_26_gram2003_checked : box27686_26_gram2003.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2002_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2003_run box27686_26_gram2003_left_eq box27686_26_gram2003_right_eq box27686_26_gram2004_checked box27686_26_gram2005_checked

private def box27686_26_gram2008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2002_right.bind (run row27686Orientation.signs 11 0x21733210217332102173321087a32173a37143717031))).map Grid.toRows)
private def box27686_26_gram2008_run0 : Option (Grid 12) := box27686_26_gram2008_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2008_run0_eq : (box27686_26_gram2002_right.bind (run row27686Orientation.signs 11 0x21733210217332102173321087a32173a37143717031)) = box27686_26_gram2008_run0 := by decide +kernel

private theorem box27686_26_gram2008_run : box27686_26_gram2002_right.bind (run row27686Orientation.signs 11 0x21733210217332102173321087a32173a37143717031) = box27686_26_gram2008_run0 :=
  box27686_26_gram2008_run0_eq

private def box27686_26_gram2008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2008_run0 0 0 1 10 (135206246471571) false).map Grid.toRows)
private def box27686_26_gram2008_left : Option (Grid 12) := box27686_26_gram2008_leftRows.map Grid.ofRows
private theorem box27686_26_gram2008_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2008_run0 0 0 1 10 (135206246471571) false = box27686_26_gram2008_left := by decide +kernel

private def box27686_26_gram2008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2008_run0 0 0 1 10 (135206246471571) true).map Grid.toRows)
private def box27686_26_gram2008_right : Option (Grid 12) := box27686_26_gram2008_rightRows.map Grid.ofRows
private theorem box27686_26_gram2008_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2008_run0 0 0 1 10 (135206246471571) true = box27686_26_gram2008_right := by decide +kernel

private def box27686_26_gram2009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2008_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b696719731862176219840914084a761a582a38273817380739143904387a182a14031a62143a7617587a3a2738173217387a175a1a471a37176213210))).map Grid.toRows)
private def box27686_26_gram2009_run0 : Option (Grid 12) := box27686_26_gram2009_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2009_run0_eq : (box27686_26_gram2008_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b696719731862176219840914084a761a582a38273817380739143904387a182a14031a62143a7617587a3a2738173217387a175a1a471a37176213210)) = box27686_26_gram2009_run0 := by decide +kernel

private def box27686_26_gram2009_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2009_run0.bind (run row27686Orientation.signs 4 0x81628132826186b9))).map Grid.toRows)
private def box27686_26_gram2009_run32 : Option (Grid 12) := box27686_26_gram2009_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2009_run32_eq : (box27686_26_gram2009_run0.bind (run row27686Orientation.signs 4 0x81628132826186b9)) = box27686_26_gram2009_run32 := by decide +kernel

private theorem box27686_26_gram2009_run : box27686_26_gram2008_left.bind (run row27686Orientation.signs 36 0x81628132826186b996b898b696719731862176219840914084a761a582a38273817380739143904387a182a14031a62143a7617587a3a2738173217387a175a1a471a37176213210) = box27686_26_gram2009_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x81628132826186b996b898b696719731862176219840914084a761a582a38273817380739143904387a182a14031a62143a7617587a3a2738173217387a175a1a471a37176213210 box27686_26_gram2009_run0_eq (box27686_26_gram2009_run32_eq)

def box27686_26_gram2009 : Tree 12 := .close 36 0x81628132826186b996b898b696719731862176219840914084a761a582a38273817380739143904387a182a14031a62143a7617587a3a2738173217387a175a1a471a37176213210
private theorem box27686_26_gram2009_checked : box27686_26_gram2009.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2008_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2009_run (by decide +kernel)

private def box27686_26_gram2010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2008_right.bind (run row27686Orientation.signs 26 0x862195409140321061a55031a6218573a273827381735073914387a15371403143a76175957487a375a154a182a1a471a3717621))).map Grid.toRows)
private def box27686_26_gram2010_run0 : Option (Grid 12) := box27686_26_gram2010_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2010_run0_eq : (box27686_26_gram2008_right.bind (run row27686Orientation.signs 26 0x862195409140321061a55031a6218573a273827381735073914387a15371403143a76175957487a375a154a182a1a471a3717621)) = box27686_26_gram2010_run0 := by decide +kernel

private theorem box27686_26_gram2010_run : box27686_26_gram2008_right.bind (run row27686Orientation.signs 26 0x862195409140321061a55031a6218573a273827381735073914387a15371403143a76175957487a375a154a182a1a471a3717621) = box27686_26_gram2010_run0 :=
  box27686_26_gram2010_run0_eq

private def box27686_26_gram2010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2010_run0 0 0 1 7 (-44578356807120) false).map Grid.toRows)
private def box27686_26_gram2010_left : Option (Grid 12) := box27686_26_gram2010_leftRows.map Grid.ofRows
private theorem box27686_26_gram2010_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2010_run0 0 0 1 7 (-44578356807120) false = box27686_26_gram2010_left := by decide +kernel

private def box27686_26_gram2010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2010_run0 0 0 1 7 (-44578356807120) true).map Grid.toRows)
private def box27686_26_gram2010_right : Option (Grid 12) := box27686_26_gram2010_rightRows.map Grid.ofRows
private theorem box27686_26_gram2010_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2010_run0 0 0 1 7 (-44578356807120) true = box27686_26_gram2010_right := by decide +kernel

private def box27686_26_gram2011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2010_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6987381739671867197317621984086b984a798b6617587a380a3b19381732173a07398539543914375a19671a4715471a3715371437197317621))).map Grid.toRows)
private def box27686_26_gram2011_run0 : Option (Grid 12) := box27686_26_gram2011_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2011_run0_eq : (box27686_26_gram2010_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6987381739671867197317621984086b984a798b6617587a380a3b19381732173a07398539543914375a19671a4715471a3715371437197317621)) = box27686_26_gram2011_run0 := by decide +kernel

private theorem box27686_26_gram2011_run : box27686_26_gram2010_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6987381739671867197317621984086b984a798b6617587a380a3b19381732173a07398539543914375a19671a4715471a3715371437197317621) = box27686_26_gram2011_run0 :=
  box27686_26_gram2011_run0_eq

def box27686_26_gram2011 : Tree 12 := .close 32 0x61b8b19898b6987381739671867197317621984086b984a798b6617587a380a3b19381732173a07398539543914375a19671a4715471a3715371437197317621
private theorem box27686_26_gram2011_checked : box27686_26_gram2011.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2010_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2011_run (by decide +kernel)

private def box27686_26_gram2012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2010_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718671537197317621984086b984a798b6617587a380a381732173a0738073985395439143904387a175a154a19671a471a37153714371973170317621))).map Grid.toRows)
private def box27686_26_gram2012_run0 : Option (Grid 12) := box27686_26_gram2012_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2012_run0_eq : (box27686_26_gram2010_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718671537197317621984086b984a798b6617587a380a381732173a0738073985395439143904387a175a154a19671a471a37153714371973170317621)) = box27686_26_gram2012_run0 := by decide +kernel

private def box27686_26_gram2012_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2012_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6))).map Grid.toRows)
private def box27686_26_gram2012_run32 : Option (Grid 12) := box27686_26_gram2012_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2012_run32_eq : (box27686_26_gram2012_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6)) = box27686_26_gram2012_run32 := by decide +kernel

private theorem box27686_26_gram2012_run : box27686_26_gram2010_right.bind (run row27686Orientation.signs 36 0x63b996b8b39898b6637596718671537197317621984086b984a798b6617587a380a381732173a0738073985395439143904387a175a154a19671a471a37153714371973170317621) = box27686_26_gram2012_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x63b996b8b39898b6637596718671537197317621984086b984a798b6617587a380a381732173a0738073985395439143904387a175a154a19671a471a37153714371973170317621 box27686_26_gram2012_run0_eq (box27686_26_gram2012_run32_eq)

def box27686_26_gram2012 : Tree 12 := .close 36 0x63b996b8b39898b6637596718671537197317621984086b984a798b6617587a380a381732173a0738073985395439143904387a175a154a19671a471a37153714371973170317621
private theorem box27686_26_gram2012_checked : box27686_26_gram2012.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2010_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2012_run (by decide +kernel)

def box27686_26_gram2010 : Tree 12 := .split 26 0x862195409140321061a55031a6218573a273827381735073914387a15371403143a76175957487a375a154a182a1a471a3717621 1 7 (-44578356807120) box27686_26_gram2011 box27686_26_gram2012
private theorem box27686_26_gram2010_checked : box27686_26_gram2010.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2008_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2010_run box27686_26_gram2010_left_eq box27686_26_gram2010_right_eq box27686_26_gram2011_checked box27686_26_gram2012_checked

def box27686_26_gram2008 : Tree 12 := .split 11 0x21733210217332102173321087a32173a37143717031 1 10 (135206246471571) box27686_26_gram2009 box27686_26_gram2010
private theorem box27686_26_gram2008_checked : box27686_26_gram2008.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2002_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2008_run box27686_26_gram2008_left_eq box27686_26_gram2008_right_eq box27686_26_gram2009_checked box27686_26_gram2010_checked

def box27686_26_gram2002 : Tree 12 := .split 1 0xa471 3 7 (37794724737578) box27686_26_gram2003 box27686_26_gram2008
private theorem box27686_26_gram2002_checked : box27686_26_gram2002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2001_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2002_run box27686_26_gram2002_left_eq box27686_26_gram2002_right_eq box27686_26_gram2003_checked box27686_26_gram2008_checked

private def box27686_26_gram2013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2001_right.bind (run row27686Orientation.signs 12 0x403176212130321043a7217387a175a1a4715471a3714371))).map Grid.toRows)
private def box27686_26_gram2013_run0 : Option (Grid 12) := box27686_26_gram2013_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2013_run0_eq : (box27686_26_gram2001_right.bind (run row27686Orientation.signs 12 0x403176212130321043a7217387a175a1a4715471a3714371)) = box27686_26_gram2013_run0 := by decide +kernel

private theorem box27686_26_gram2013_run : box27686_26_gram2001_right.bind (run row27686Orientation.signs 12 0x403176212130321043a7217387a175a1a4715471a3714371) = box27686_26_gram2013_run0 :=
  box27686_26_gram2013_run0_eq

private def box27686_26_gram2013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2013_run0 0 0 3 7 (37794724737578) false).map Grid.toRows)
private def box27686_26_gram2013_left : Option (Grid 12) := box27686_26_gram2013_leftRows.map Grid.ofRows
private theorem box27686_26_gram2013_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2013_run0 0 0 3 7 (37794724737578) false = box27686_26_gram2013_left := by decide +kernel

private def box27686_26_gram2013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2013_run0 0 0 3 7 (37794724737578) true).map Grid.toRows)
private def box27686_26_gram2013_right : Option (Grid 12) := box27686_26_gram2013_rightRows.map Grid.ofRows
private theorem box27686_26_gram2013_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2013_run0 0 0 3 7 (37794724737578) true = box27686_26_gram2013_right := by decide +kernel

private def box27686_26_gram2014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2013_left.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283827352739543b571b3715371b176b193b783762195402130321061a56175b794b38495749143b16297315031a621762191402130321084a743a7617587a375a32173a3715371))).map Grid.toRows)
private def box27686_26_gram2014_run0 : Option (Grid 12) := box27686_26_gram2014_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2014_run0_eq : (box27686_26_gram2013_left.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283827352739543b571b3715371b176b193b783762195402130321061a56175b794b38495749143b16297315031a621762191402130321084a743a7617587a375a32173a3715371)) = box27686_26_gram2014_run0 := by decide +kernel

private def box27686_26_gram2014_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2014_run0.bind (run row27686Orientation.signs 8 0x21b6b265b593b193b283827352739543))).map Grid.toRows)
private def box27686_26_gram2014_run32 : Option (Grid 12) := box27686_26_gram2014_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2014_run32_eq : (box27686_26_gram2014_run0.bind (run row27686Orientation.signs 8 0x21b6b265b593b193b283827352739543)) = box27686_26_gram2014_run32 := by decide +kernel

private theorem box27686_26_gram2014_run : box27686_26_gram2013_left.bind (run row27686Orientation.signs 40 0x21b6b265b593b193b283827352739543b571b3715371b176b193b783762195402130321061a56175b794b38495749143b16297315031a621762191402130321084a743a7617587a375a32173a3715371) = box27686_26_gram2014_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x21b6b265b593b193b283827352739543b571b3715371b176b193b783762195402130321061a56175b794b38495749143b16297315031a621762191402130321084a743a7617587a375a32173a3715371 box27686_26_gram2014_run0_eq (box27686_26_gram2014_run32_eq)

def box27686_26_gram2014 : Tree 12 := .close 40 0x21b6b265b593b193b283827352739543b571b3715371b176b193b783762195402130321061a56175b794b38495749143b16297315031a621762191402130321084a743a7617587a375a32173a3715371
private theorem box27686_26_gram2014_checked : box27686_26_gram2014.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2013_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2014_run (by decide +kernel)

private def box27686_26_gram2015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2013_right.bind (run row27686Orientation.signs 29 0x21303210a273827381732173a9402130321061752173a0739143703297314231403176212130321043a7617587a321739143a072a37143717031))).map Grid.toRows)
private def box27686_26_gram2015_run0 : Option (Grid 12) := box27686_26_gram2015_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2015_run0_eq : (box27686_26_gram2013_right.bind (run row27686Orientation.signs 29 0x21303210a273827381732173a9402130321061752173a0739143703297314231403176212130321043a7617587a321739143a072a37143717031)) = box27686_26_gram2015_run0 := by decide +kernel

private theorem box27686_26_gram2015_run : box27686_26_gram2013_right.bind (run row27686Orientation.signs 29 0x21303210a273827381732173a9402130321061752173a0739143703297314231403176212130321043a7617587a321739143a072a37143717031) = box27686_26_gram2015_run0 :=
  box27686_26_gram2015_run0_eq

private def box27686_26_gram2015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2015_run0 0 0 1 10 (135206246471571) false).map Grid.toRows)
private def box27686_26_gram2015_left : Option (Grid 12) := box27686_26_gram2015_leftRows.map Grid.ofRows
private theorem box27686_26_gram2015_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2015_run0 0 0 1 10 (135206246471571) false = box27686_26_gram2015_left := by decide +kernel

private def box27686_26_gram2015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2015_run0 0 0 1 10 (135206246471571) true).map Grid.toRows)
private def box27686_26_gram2015_right : Option (Grid 12) := box27686_26_gram2015_rightRows.map Grid.ofRows
private theorem box27686_26_gram2015_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2015_run0 0 0 1 10 (135206246471571) true = box27686_26_gram2015_right := by decide +kernel

private def box27686_26_gram2016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2015_left.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b371b17661a5b794b162b7819731a6217621914061a590a3b19387a1a62161a5b384a974817387a1a62184a761a581739753954387a1537153419731a621914061a5957487a390a3a27352738173a07387a175a154a1a471a371a621))).map Grid.toRows)
private def box27686_26_gram2016_run0 : Option (Grid 12) := box27686_26_gram2016_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2016_run0_eq : (box27686_26_gram2015_left.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b371b17661a5b794b162b7819731a6217621914061a590a3b19387a1a62161a5b384a974817387a1a62184a761a581739753954387a1537153419731a621914061a5957487a390a3a27352738173a07387a175a154a1a471a371a621)) = box27686_26_gram2016_run0 := by decide +kernel

private def box27686_26_gram2016_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2016_run0.bind (run row27686Orientation.signs 19 0x21b6b265b593b193b283b371b17661a5b794b162b7819731a6217621914061a590a3b19387a1))).map Grid.toRows)
private def box27686_26_gram2016_run32 : Option (Grid 12) := box27686_26_gram2016_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2016_run32_eq : (box27686_26_gram2016_run0.bind (run row27686Orientation.signs 19 0x21b6b265b593b193b283b371b17661a5b794b162b7819731a6217621914061a590a3b19387a1)) = box27686_26_gram2016_run32 := by decide +kernel

private theorem box27686_26_gram2016_run : box27686_26_gram2015_left.bind (run row27686Orientation.signs 51 0x21b6b265b593b193b283b371b17661a5b794b162b7819731a6217621914061a590a3b19387a1a62161a5b384a974817387a1a62184a761a581739753954387a1537153419731a621914061a5957487a390a3a27352738173a07387a175a154a1a471a371a621) = box27686_26_gram2016_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x21b6b265b593b193b283b371b17661a5b794b162b7819731a6217621914061a590a3b19387a1a62161a5b384a974817387a1a62184a761a581739753954387a1537153419731a621914061a5957487a390a3a27352738173a07387a175a154a1a471a371a621 box27686_26_gram2016_run0_eq (box27686_26_gram2016_run32_eq)

def box27686_26_gram2016 : Tree 12 := .close 51 0x21b6b265b593b193b283b371b17661a5b794b162b7819731a6217621914061a590a3b19387a1a62161a5b384a974817387a1a62184a761a581739753954387a1537153419731a621914061a5957487a390a3a27352738173a07387a175a154a1a471a371a621
private theorem box27686_26_gram2016_checked : box27686_26_gram2016.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2015_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2016_run (by decide +kernel)

private def box27686_26_gram2017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2015_right.bind (run row27686Orientation.signs 32 0xb17661a5b193b781b371a62176219140b17661a56175b79475a390a3b193b78381739143b16287a1537197314031a6217621a940914043a761a5b38487a375a390a384a282a1a471a371a031a621))).map Grid.toRows)
private def box27686_26_gram2017_run0 : Option (Grid 12) := box27686_26_gram2017_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2017_run0_eq : (box27686_26_gram2015_right.bind (run row27686Orientation.signs 32 0xb17661a5b193b781b371a62176219140b17661a56175b79475a390a3b193b78381739143b16287a1537197314031a6217621a940914043a761a5b38487a375a390a384a282a1a471a371a031a621)) = box27686_26_gram2017_run0 := by decide +kernel

private def box27686_26_gram2017_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2017_run0.bind (run row27686Orientation.signs 7 0xb17661a5b193b781b371a6217621))).map Grid.toRows)
private def box27686_26_gram2017_run32 : Option (Grid 12) := box27686_26_gram2017_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2017_run32_eq : (box27686_26_gram2017_run0.bind (run row27686Orientation.signs 7 0xb17661a5b193b781b371a6217621)) = box27686_26_gram2017_run32 := by decide +kernel

private theorem box27686_26_gram2017_run : box27686_26_gram2015_right.bind (run row27686Orientation.signs 39 0xb17661a5b193b781b371a62176219140b17661a56175b79475a390a3b193b78381739143b16287a1537197314031a6217621a940914043a761a5b38487a375a390a384a282a1a471a371a031a621) = box27686_26_gram2017_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb17661a5b193b781b371a62176219140b17661a56175b79475a390a3b193b78381739143b16287a1537197314031a6217621a940914043a761a5b38487a375a390a384a282a1a471a371a031a621 box27686_26_gram2017_run0_eq (box27686_26_gram2017_run32_eq)

def box27686_26_gram2017 : Tree 12 := .close 39 0xb17661a5b193b781b371a62176219140b17661a56175b79475a390a3b193b78381739143b16287a1537197314031a6217621a940914043a761a5b38487a375a390a384a282a1a471a371a031a621
private theorem box27686_26_gram2017_checked : box27686_26_gram2017.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2015_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2017_run (by decide +kernel)

def box27686_26_gram2015 : Tree 12 := .split 29 0x21303210a273827381732173a9402130321061752173a0739143703297314231403176212130321043a7617587a321739143a072a37143717031 1 10 (135206246471571) box27686_26_gram2016 box27686_26_gram2017
private theorem box27686_26_gram2015_checked : box27686_26_gram2015.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2013_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2015_run box27686_26_gram2015_left_eq box27686_26_gram2015_right_eq box27686_26_gram2016_checked box27686_26_gram2017_checked

def box27686_26_gram2013 : Tree 12 := .split 12 0x403176212130321043a7217387a175a1a4715471a3714371 3 7 (37794724737578) box27686_26_gram2014 box27686_26_gram2015
private theorem box27686_26_gram2013_checked : box27686_26_gram2013.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2001_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2013_run box27686_26_gram2013_left_eq box27686_26_gram2013_right_eq box27686_26_gram2014_checked box27686_26_gram2015_checked

def box27686_26_gram2001 : Tree 12 := .split 3 0x43a761a5a371 1 7 (-38946335238856) box27686_26_gram2002 box27686_26_gram2013
theorem box27686_26_gram2001_checked : box27686_26_gram2001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1989_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2001_run box27686_26_gram2001_left_eq box27686_26_gram2001_right_eq box27686_26_gram2002_checked box27686_26_gram2013_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
