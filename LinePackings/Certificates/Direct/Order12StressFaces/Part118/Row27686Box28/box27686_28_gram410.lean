module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram404_right.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471))).map Grid.toRows)
private def box27686_28_gram410_run0 : Option (Grid 12) := box27686_28_gram410_run0Rows.map Grid.ofRows
private theorem box27686_28_gram410_run0_eq : (box27686_28_gram404_right.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471)) = box27686_28_gram410_run0 := by decide +kernel

private theorem box27686_28_gram410_run : box27686_28_gram404_right.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471) = box27686_28_gram410_run0 :=
  box27686_28_gram410_run0_eq

private def box27686_28_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram410_run0 0 0 3 7 (-14329785043531) false).map Grid.toRows)
private def box27686_28_gram410_left : Option (Grid 12) := box27686_28_gram410_leftRows.map Grid.ofRows
private theorem box27686_28_gram410_left_eq : splitChild? row27686Orientation.signs box27686_28_gram410_run0 0 0 3 7 (-14329785043531) false = box27686_28_gram410_left := by decide +kernel

private def box27686_28_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram410_run0 0 0 3 7 (-14329785043531) true).map Grid.toRows)
private def box27686_28_gram410_right : Option (Grid 12) := box27686_28_gram410_rightRows.map Grid.ofRows
private theorem box27686_28_gram410_right_eq : splitChild? row27686Orientation.signs box27686_28_gram410_run0 0 0 3 7 (-14329785043531) true = box27686_28_gram410_right := by decide +kernel

private theorem box27686_28_gram411_run : box27686_28_gram410_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram410_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram410_left

private def box27686_28_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram410_left 0 0 1 7 (-85142843986939) false).map Grid.toRows)
private def box27686_28_gram411_left : Option (Grid 12) := box27686_28_gram411_leftRows.map Grid.ofRows
private theorem box27686_28_gram411_left_eq : splitChild? row27686Orientation.signs box27686_28_gram410_left 0 0 1 7 (-85142843986939) false = box27686_28_gram411_left := by decide +kernel

private def box27686_28_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram410_left 0 0 1 7 (-85142843986939) true).map Grid.toRows)
private def box27686_28_gram411_right : Option (Grid 12) := box27686_28_gram411_rightRows.map Grid.ofRows
private theorem box27686_28_gram411_right_eq : splitChild? row27686Orientation.signs box27686_28_gram410_left 0 0 1 7 (-85142843986939) true = box27686_28_gram411_right := by decide +kernel

private def box27686_28_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram411_left.bind (run row27686Orientation.signs 31 0x874181738741a9408493a98397419840914084932173807398538571847153714031327087a375a38493a073985395439143a4715471a371537143717031))).map Grid.toRows)
private def box27686_28_gram412_run0 : Option (Grid 12) := box27686_28_gram412_run0Rows.map Grid.ofRows
private theorem box27686_28_gram412_run0_eq : (box27686_28_gram411_left.bind (run row27686Orientation.signs 31 0x874181738741a9408493a98397419840914084932173807398538571847153714031327087a375a38493a073985395439143a4715471a371537143717031)) = box27686_28_gram412_run0 := by decide +kernel

private theorem box27686_28_gram412_run : box27686_28_gram411_left.bind (run row27686Orientation.signs 31 0x874181738741a9408493a98397419840914084932173807398538571847153714031327087a375a38493a073985395439143a4715471a371537143717031) = box27686_28_gram412_run0 :=
  box27686_28_gram412_run0_eq

private def box27686_28_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram412_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram412_left : Option (Grid 12) := box27686_28_gram412_leftRows.map Grid.ofRows
private theorem box27686_28_gram412_left_eq : splitChild? row27686Orientation.signs box27686_28_gram412_run0 0 0 1 10 (107688636678228) false = box27686_28_gram412_left := by decide +kernel

private def box27686_28_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram412_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram412_right : Option (Grid 12) := box27686_28_gram412_rightRows.map Grid.ofRows
private theorem box27686_28_gram412_right_eq : splitChild? row27686Orientation.signs box27686_28_gram412_run0 0 0 1 10 (107688636678228) true = box27686_28_gram412_right := by decide +kernel

private def box27686_28_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram412_left.bind (run row27686Orientation.signs 32 0x805185b995b8b59885a7957497839873b5739573857387a154a1a48187419731b398b794917498a3b78397839873817387a1547153718741a940817387a175a184a1a471a371))).map Grid.toRows)
private def box27686_28_gram413_run0 : Option (Grid 12) := box27686_28_gram413_run0Rows.map Grid.ofRows
private theorem box27686_28_gram413_run0_eq : (box27686_28_gram412_left.bind (run row27686Orientation.signs 32 0x805185b995b8b59885a7957497839873b5739573857387a154a1a48187419731b398b794917498a3b78397839873817387a1547153718741a940817387a175a184a1a471a371)) = box27686_28_gram413_run0 := by decide +kernel

private def box27686_28_gram413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram413_run0.bind (run row27686Orientation.signs 3 0x805185b995b8))).map Grid.toRows)
private def box27686_28_gram413_run32 : Option (Grid 12) := box27686_28_gram413_run32Rows.map Grid.ofRows
private theorem box27686_28_gram413_run32_eq : (box27686_28_gram413_run0.bind (run row27686Orientation.signs 3 0x805185b995b8)) = box27686_28_gram413_run32 := by decide +kernel

private theorem box27686_28_gram413_run : box27686_28_gram412_left.bind (run row27686Orientation.signs 35 0x805185b995b8b59885a7957497839873b5739573857387a154a1a48187419731b398b794917498a3b78397839873817387a1547153718741a940817387a175a184a1a471a371) = box27686_28_gram413_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x805185b995b8b59885a7957497839873b5739573857387a154a1a48187419731b398b794917498a3b78397839873817387a1547153718741a940817387a175a184a1a471a371 box27686_28_gram413_run0_eq (box27686_28_gram413_run32_eq)

def box27686_28_gram413 : Tree 12 := .close 35 0x805185b995b8b59885a7957497839873b5739573857387a154a1a48187419731b398b794917498a3b78397839873817387a1547153718741a940817387a175a184a1a471a371
private theorem box27686_28_gram413_checked : box27686_28_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram412_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram413_run (by decide +kernel)

private def box27686_28_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram412_right.bind (run row27686Orientation.signs 32 0x409898b696a386738073a6537653763287a18091847186b963b996b8b398917496a39783987391738173a653b35287a18741862163b996b8b398b2659873b57382738173b35287a196a1b78187418621b398b198b265917497839873b5738273817387a1b7818741b398b198b794917497839873817387a18741b193817387a18741b3989873817387a18741817387a184a18741a675817387a184a1874161a58173a653635284a18741a940632052738173605284715371a041974087a390a3a9835273507375a1a471a371a041))).map Grid.toRows)
private def box27686_28_gram414_run0 : Option (Grid 12) := box27686_28_gram414_run0Rows.map Grid.ofRows
private theorem box27686_28_gram414_run0_eq : (box27686_28_gram412_right.bind (run row27686Orientation.signs 32 0x409898b696a386738073a6537653763287a18091847186b963b996b8b398917496a39783987391738173a653b35287a18741862163b996b8b398b2659873b57382738173b35287a196a1b78187418621b398b198b265917497839873b5738273817387a1b7818741b398b198b794917497839873817387a18741b193817387a18741b3989873817387a18741817387a184a18741a675817387a184a1874161a58173a653635284a18741a940632052738173605284715371a041974087a390a3a9835273507375a1a471a371a041)) = box27686_28_gram414_run0 := by decide +kernel

private def box27686_28_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram414_run0.bind (run row27686Orientation.signs 32 0x409898b696a386738073a6537653763287a18091847186b963b996b8b398917496a39783987391738173a653b35287a18741862163b996b8b398b2659873b57382738173b35287a196a1b78187418621b398b198b265917497839873b5738273817387a1b7818741b398b198b794917497839873817387a18741b193817387a18741b3989873817387a187418173))).map Grid.toRows)
private def box27686_28_gram414_run32 : Option (Grid 12) := box27686_28_gram414_run32Rows.map Grid.ofRows
private theorem box27686_28_gram414_run32_eq : (box27686_28_gram414_run0.bind (run row27686Orientation.signs 32 0x409898b696a386738073a6537653763287a18091847186b963b996b8b398917496a39783987391738173a653b35287a18741862163b996b8b398b2659873b57382738173b35287a196a1b78187418621b398b198b265917497839873b5738273817387a1b7818741b398b198b794917497839873817387a18741b193817387a18741b3989873817387a187418173)) = box27686_28_gram414_run32 := by decide +kernel

private def box27686_28_gram414_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram414_run32.bind (run row27686Orientation.signs 32 0x409898b696a386738073a6537653763287a18091847186b963b996b8b398917496a39783987391738173a653b35287a18741862163b996b8b398b2659873b57382738173b35287a196a1b7818741))).map Grid.toRows)
private def box27686_28_gram414_run64 : Option (Grid 12) := box27686_28_gram414_run64Rows.map Grid.ofRows
private theorem box27686_28_gram414_run64_eq : (box27686_28_gram414_run32.bind (run row27686Orientation.signs 32 0x409898b696a386738073a6537653763287a18091847186b963b996b8b398917496a39783987391738173a653b35287a18741862163b996b8b398b2659873b57382738173b35287a196a1b7818741)) = box27686_28_gram414_run64 := by decide +kernel

private def box27686_28_gram414_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram414_run64.bind (run row27686Orientation.signs 7 0x409898b696a386738073a6537653))).map Grid.toRows)
private def box27686_28_gram414_run96 : Option (Grid 12) := box27686_28_gram414_run96Rows.map Grid.ofRows
private theorem box27686_28_gram414_run96_eq : (box27686_28_gram414_run64.bind (run row27686Orientation.signs 7 0x409898b696a386738073a6537653)) = box27686_28_gram414_run96 := by decide +kernel

private theorem box27686_28_gram414_run : box27686_28_gram412_right.bind (run row27686Orientation.signs 103 0x409898b696a386738073a6537653763287a18091847186b963b996b8b398917496a39783987391738173a653b35287a18741862163b996b8b398b2659873b57382738173b35287a196a1b78187418621b398b198b265917497839873b5738273817387a1b7818741b398b198b794917497839873817387a18741b193817387a18741b3989873817387a18741817387a184a18741a675817387a184a1874161a58173a653635284a18741a940632052738173605284715371a041974087a390a3a9835273507375a1a471a371a041) = box27686_28_gram414_run96 :=
  run_from_eq row27686Orientation.signs 32 71 0x409898b696a386738073a6537653763287a18091847186b963b996b8b398917496a39783987391738173a653b35287a18741862163b996b8b398b2659873b57382738173b35287a196a1b78187418621b398b198b265917497839873b5738273817387a1b7818741b398b198b794917497839873817387a18741b193817387a18741b3989873817387a18741817387a184a18741a675817387a184a1874161a58173a653635284a18741a940632052738173605284715371a041974087a390a3a9835273507375a1a471a371a041 box27686_28_gram414_run0_eq (run_from_eq row27686Orientation.signs 32 39 0x409898b696a386738073a6537653763287a18091847186b963b996b8b398917496a39783987391738173a653b35287a18741862163b996b8b398b2659873b57382738173b35287a196a1b78187418621b398b198b265917497839873b5738273817387a1b7818741b398b198b794917497839873817387a18741b193817387a18741b3989873817387a187418173 box27686_28_gram414_run32_eq (run_from_eq row27686Orientation.signs 32 7 0x409898b696a386738073a6537653763287a18091847186b963b996b8b398917496a39783987391738173a653b35287a18741862163b996b8b398b2659873b57382738173b35287a196a1b7818741 box27686_28_gram414_run64_eq (box27686_28_gram414_run96_eq)))

def box27686_28_gram414 : Tree 12 := .close 103 0x409898b696a386738073a6537653763287a18091847186b963b996b8b398917496a39783987391738173a653b35287a18741862163b996b8b398b2659873b57382738173b35287a196a1b78187418621b398b198b265917497839873b5738273817387a1b7818741b398b198b794917497839873817387a18741b193817387a18741b3989873817387a18741817387a184a18741a675817387a184a1874161a58173a653635284a18741a940632052738173605284715371a041974087a390a3a9835273507375a1a471a371a041
private theorem box27686_28_gram414_checked : box27686_28_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram412_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram414_run (by decide +kernel)

def box27686_28_gram412 : Tree 12 := .split 31 0x874181738741a9408493a98397419840914084932173807398538571847153714031327087a375a38493a073985395439143a4715471a371537143717031 1 10 (107688636678228) box27686_28_gram413 box27686_28_gram414
private theorem box27686_28_gram412_checked : box27686_28_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram411_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram412_run box27686_28_gram412_left_eq box27686_28_gram412_right_eq box27686_28_gram413_checked box27686_28_gram414_checked

private def box27686_28_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram411_right.bind (run row27686Orientation.signs 21 0x52738471213032108473217350739853954385714031327087a375a3a073914375a1a371537143717031))).map Grid.toRows)
private def box27686_28_gram415_run0 : Option (Grid 12) := box27686_28_gram415_run0Rows.map Grid.ofRows
private theorem box27686_28_gram415_run0_eq : (box27686_28_gram411_right.bind (run row27686Orientation.signs 21 0x52738471213032108473217350739853954385714031327087a375a3a073914375a1a371537143717031)) = box27686_28_gram415_run0 := by decide +kernel

private theorem box27686_28_gram415_run : box27686_28_gram411_right.bind (run row27686Orientation.signs 21 0x52738471213032108473217350739853954385714031327087a375a3a073914375a1a371537143717031) = box27686_28_gram415_run0 :=
  box27686_28_gram415_run0_eq

private def box27686_28_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram415_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram415_left : Option (Grid 12) := box27686_28_gram415_leftRows.map Grid.ofRows
private theorem box27686_28_gram415_left_eq : splitChild? row27686Orientation.signs box27686_28_gram415_run0 0 0 1 10 (107688636678228) false = box27686_28_gram415_left := by decide +kernel

private def box27686_28_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram415_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram415_right : Option (Grid 12) := box27686_28_gram415_rightRows.map Grid.ofRows
private theorem box27686_28_gram415_right_eq : splitChild? row27686Orientation.signs box27686_28_gram415_run0 0 0 1 10 (107688636678228) true = box27686_28_gram415_right := by decide +kernel

private def box27686_28_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram415_left.bind (run row27686Orientation.signs 32 0xa9659574a69397839562635287a163b996b8b398a67598a352738173763287a196a187419731862198402130321061a5a67592a3a2738273817321738073a653635287a184a18741a940213032108493a9835273817321735371a041984021306320321087a380a384932173605275a184a154a1a471a37121303210))).map Grid.toRows)
private def box27686_28_gram416_run0 : Option (Grid 12) := box27686_28_gram416_run0Rows.map Grid.ofRows
private theorem box27686_28_gram416_run0_eq : (box27686_28_gram415_left.bind (run row27686Orientation.signs 32 0xa9659574a69397839562635287a163b996b8b398a67598a352738173763287a196a187419731862198402130321061a5a67592a3a2738273817321738073a653635287a184a18741a940213032108493a9835273817321735371a041984021306320321087a380a384932173605275a184a154a1a471a37121303210)) = box27686_28_gram416_run0 := by decide +kernel

private def box27686_28_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram416_run0.bind (run row27686Orientation.signs 30 0xa9659574a69397839562635287a163b996b8b398a67598a352738173763287a196a187419731862198402130321061a5a67592a3a273827381732173))).map Grid.toRows)
private def box27686_28_gram416_run32 : Option (Grid 12) := box27686_28_gram416_run32Rows.map Grid.ofRows
private theorem box27686_28_gram416_run32_eq : (box27686_28_gram416_run0.bind (run row27686Orientation.signs 30 0xa9659574a69397839562635287a163b996b8b398a67598a352738173763287a196a187419731862198402130321061a5a67592a3a273827381732173)) = box27686_28_gram416_run32 := by decide +kernel

private theorem box27686_28_gram416_run : box27686_28_gram415_left.bind (run row27686Orientation.signs 62 0xa9659574a69397839562635287a163b996b8b398a67598a352738173763287a196a187419731862198402130321061a5a67592a3a2738273817321738073a653635287a184a18741a940213032108493a9835273817321735371a041984021306320321087a380a384932173605275a184a154a1a471a37121303210) = box27686_28_gram416_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xa9659574a69397839562635287a163b996b8b398a67598a352738173763287a196a187419731862198402130321061a5a67592a3a2738273817321738073a653635287a184a18741a940213032108493a9835273817321735371a041984021306320321087a380a384932173605275a184a154a1a471a37121303210 box27686_28_gram416_run0_eq (box27686_28_gram416_run32_eq)

def box27686_28_gram416 : Tree 12 := .close 62 0xa9659574a69397839562635287a163b996b8b398a67598a352738173763287a196a187419731862198402130321061a5a67592a3a2738273817321738073a653635287a184a18741a940213032108493a9835273817321735371a041984021306320321087a380a384932173605275a184a154a1a471a37121303210
private theorem box27686_28_gram416_checked : box27686_28_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram415_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram416_run (by decide +kernel)

private def box27686_28_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram415_right.bind (run row27686Orientation.signs 32 0x635276325273635287a121303210527381732173213032102173213032108493217387a1a94098402130321064a58493a98381732173847154715371a041984021306320321087a380a3849321738073605287a175a1a471a371a04121303210))).map Grid.toRows)
private def box27686_28_gram417_run0 : Option (Grid 12) := box27686_28_gram417_run0Rows.map Grid.ofRows
private theorem box27686_28_gram417_run0_eq : (box27686_28_gram415_right.bind (run row27686Orientation.signs 32 0x635276325273635287a121303210527381732173213032102173213032108493217387a1a94098402130321064a58493a98381732173847154715371a041984021306320321087a380a3849321738073605287a175a1a471a371a04121303210)) = box27686_28_gram417_run0 := by decide +kernel

private def box27686_28_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram417_run0.bind (run row27686Orientation.signs 16 0x635276325273635287a121303210527381732173213032102173213032108493))).map Grid.toRows)
private def box27686_28_gram417_run32 : Option (Grid 12) := box27686_28_gram417_run32Rows.map Grid.ofRows
private theorem box27686_28_gram417_run32_eq : (box27686_28_gram417_run0.bind (run row27686Orientation.signs 16 0x635276325273635287a121303210527381732173213032102173213032108493)) = box27686_28_gram417_run32 := by decide +kernel

private theorem box27686_28_gram417_run : box27686_28_gram415_right.bind (run row27686Orientation.signs 48 0x635276325273635287a121303210527381732173213032102173213032108493217387a1a94098402130321064a58493a98381732173847154715371a041984021306320321087a380a3849321738073605287a175a1a471a371a04121303210) = box27686_28_gram417_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x635276325273635287a121303210527381732173213032102173213032108493217387a1a94098402130321064a58493a98381732173847154715371a041984021306320321087a380a3849321738073605287a175a1a471a371a04121303210 box27686_28_gram417_run0_eq (box27686_28_gram417_run32_eq)

private def box27686_28_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram417_run32 0 0 3 7 (-20210692644388) false).map Grid.toRows)
private def box27686_28_gram417_left : Option (Grid 12) := box27686_28_gram417_leftRows.map Grid.ofRows
private theorem box27686_28_gram417_left_eq : splitChild? row27686Orientation.signs box27686_28_gram417_run32 0 0 3 7 (-20210692644388) false = box27686_28_gram417_left := by decide +kernel

private def box27686_28_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram417_run32 0 0 3 7 (-20210692644388) true).map Grid.toRows)
private def box27686_28_gram417_right : Option (Grid 12) := box27686_28_gram417_rightRows.map Grid.ofRows
private theorem box27686_28_gram417_right_eq : splitChild? row27686Orientation.signs box27686_28_gram417_run32 0 0 3 7 (-20210692644388) true = box27686_28_gram417_right := by decide +kernel

private def box27686_28_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram417_left.bind (run row27686Orientation.signs 32 0x5493956296b898b696a392a39873a2735273a6536352637197418621a94091402130321086b996b861a5a67596a390a398738273527381732173a6536352763287a196a1637153719741a04140318621a94091402130321061a5a67587a375a382a390a3a983a2738273527381732173a073a653914363527632a371537143717031))).map Grid.toRows)
private def box27686_28_gram418_run0 : Option (Grid 12) := box27686_28_gram418_run0Rows.map Grid.ofRows
private theorem box27686_28_gram418_run0_eq : (box27686_28_gram417_left.bind (run row27686Orientation.signs 32 0x5493956296b898b696a392a39873a2735273a6536352637197418621a94091402130321086b996b861a5a67596a390a398738273527381732173a6536352763287a196a1637153719741a04140318621a94091402130321061a5a67587a375a382a390a3a983a2738273527381732173a073a653914363527632a371537143717031)) = box27686_28_gram418_run0 := by decide +kernel

private def box27686_28_gram418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram418_run0.bind (run row27686Orientation.signs 32 0x5493956296b898b696a392a39873a2735273a6536352637197418621a94091402130321086b996b861a5a67596a390a398738273527381732173a6536352763287a1))).map Grid.toRows)
private def box27686_28_gram418_run32 : Option (Grid 12) := box27686_28_gram418_run32Rows.map Grid.ofRows
private theorem box27686_28_gram418_run32_eq : (box27686_28_gram418_run0.bind (run row27686Orientation.signs 32 0x5493956296b898b696a392a39873a2735273a6536352637197418621a94091402130321086b996b861a5a67596a390a398738273527381732173a6536352763287a1)) = box27686_28_gram418_run32 := by decide +kernel

private def box27686_28_gram418_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram418_run32.bind (run row27686Orientation.signs 1 0x5493))).map Grid.toRows)
private def box27686_28_gram418_run64 : Option (Grid 12) := box27686_28_gram418_run64Rows.map Grid.ofRows
private theorem box27686_28_gram418_run64_eq : (box27686_28_gram418_run32.bind (run row27686Orientation.signs 1 0x5493)) = box27686_28_gram418_run64 := by decide +kernel

private theorem box27686_28_gram418_run : box27686_28_gram417_left.bind (run row27686Orientation.signs 65 0x5493956296b898b696a392a39873a2735273a6536352637197418621a94091402130321086b996b861a5a67596a390a398738273527381732173a6536352763287a196a1637153719741a04140318621a94091402130321061a5a67587a375a382a390a3a983a2738273527381732173a073a653914363527632a371537143717031) = box27686_28_gram418_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x5493956296b898b696a392a39873a2735273a6536352637197418621a94091402130321086b996b861a5a67596a390a398738273527381732173a6536352763287a196a1637153719741a04140318621a94091402130321061a5a67587a375a382a390a3a983a2738273527381732173a073a653914363527632a371537143717031 box27686_28_gram418_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x5493956296b898b696a392a39873a2735273a6536352637197418621a94091402130321086b996b861a5a67596a390a398738273527381732173a6536352763287a1 box27686_28_gram418_run32_eq (box27686_28_gram418_run64_eq))

def box27686_28_gram418 : Tree 12 := .close 65 0x5493956296b898b696a392a39873a2735273a6536352637197418621a94091402130321086b996b861a5a67596a390a398738273527381732173a6536352763287a196a1637153719741a04140318621a94091402130321061a5a67587a375a382a390a3a983a2738273527381732173a073a653914363527632a371537143717031
private theorem box27686_28_gram418_checked : box27686_28_gram418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram417_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram418_run (by decide +kernel)

private def box27686_28_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram417_right.bind (run row27686Orientation.signs 32 0x604164906190645060a996b898b696a5a675a6939562635260527632862198402130321086b996b861a5957496a392a390a397839873a273827352738173217380735073a653635287a196a1847153718621a94098402130321061a5a67587a375a382a390a3a983a2738273527381732173a073a653a371637197317031))).map Grid.toRows)
private def box27686_28_gram419_run0 : Option (Grid 12) := box27686_28_gram419_run0Rows.map Grid.ofRows
private theorem box27686_28_gram419_run0_eq : (box27686_28_gram417_right.bind (run row27686Orientation.signs 32 0x604164906190645060a996b898b696a5a675a6939562635260527632862198402130321086b996b861a5957496a392a390a397839873a273827352738173217380735073a653635287a196a1847153718621a94098402130321061a5a67587a375a382a390a3a983a2738273527381732173a073a653a371637197317031)) = box27686_28_gram419_run0 := by decide +kernel

private def box27686_28_gram419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram419_run0.bind (run row27686Orientation.signs 31 0x604164906190645060a996b898b696a5a675a6939562635260527632862198402130321086b996b861a5957496a392a390a397839873a273827352738173))).map Grid.toRows)
private def box27686_28_gram419_run32 : Option (Grid 12) := box27686_28_gram419_run32Rows.map Grid.ofRows
private theorem box27686_28_gram419_run32_eq : (box27686_28_gram419_run0.bind (run row27686Orientation.signs 31 0x604164906190645060a996b898b696a5a675a6939562635260527632862198402130321086b996b861a5957496a392a390a397839873a273827352738173)) = box27686_28_gram419_run32 := by decide +kernel

private theorem box27686_28_gram419_run : box27686_28_gram417_right.bind (run row27686Orientation.signs 63 0x604164906190645060a996b898b696a5a675a6939562635260527632862198402130321086b996b861a5957496a392a390a397839873a273827352738173217380735073a653635287a196a1847153718621a94098402130321061a5a67587a375a382a390a3a983a2738273527381732173a073a653a371637197317031) = box27686_28_gram419_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x604164906190645060a996b898b696a5a675a6939562635260527632862198402130321086b996b861a5957496a392a390a397839873a273827352738173217380735073a653635287a196a1847153718621a94098402130321061a5a67587a375a382a390a3a983a2738273527381732173a073a653a371637197317031 box27686_28_gram419_run0_eq (box27686_28_gram419_run32_eq)

def box27686_28_gram419 : Tree 12 := .close 63 0x604164906190645060a996b898b696a5a675a6939562635260527632862198402130321086b996b861a5957496a392a390a397839873a273827352738173217380735073a653635287a196a1847153718621a94098402130321061a5a67587a375a382a390a3a983a2738273527381732173a073a653a371637197317031
private theorem box27686_28_gram419_checked : box27686_28_gram419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram417_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram419_run (by decide +kernel)

def box27686_28_gram417 : Tree 12 := .split 48 0x635276325273635287a121303210527381732173213032102173213032108493217387a1a94098402130321064a58493a98381732173847154715371a041984021306320321087a380a3849321738073605287a175a1a471a371a04121303210 3 7 (-20210692644388) box27686_28_gram418 box27686_28_gram419
private theorem box27686_28_gram417_checked : box27686_28_gram417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram415_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram417_run box27686_28_gram417_left_eq box27686_28_gram417_right_eq box27686_28_gram418_checked box27686_28_gram419_checked

def box27686_28_gram415 : Tree 12 := .split 21 0x52738471213032108473217350739853954385714031327087a375a3a073914375a1a371537143717031 1 10 (107688636678228) box27686_28_gram416 box27686_28_gram417
private theorem box27686_28_gram415_checked : box27686_28_gram415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram411_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram415_run box27686_28_gram415_left_eq box27686_28_gram415_right_eq box27686_28_gram416_checked box27686_28_gram417_checked

def box27686_28_gram411 : Tree 12 := .split 0 0x0 1 7 (-85142843986939) box27686_28_gram412 box27686_28_gram415
private theorem box27686_28_gram411_checked : box27686_28_gram411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram410_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram411_run box27686_28_gram411_left_eq box27686_28_gram411_right_eq box27686_28_gram412_checked box27686_28_gram415_checked

private theorem box27686_28_gram420_run : box27686_28_gram410_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram410_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram410_right

private def box27686_28_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram410_right 0 0 1 7 (-85142843986939) false).map Grid.toRows)
private def box27686_28_gram420_left : Option (Grid 12) := box27686_28_gram420_leftRows.map Grid.ofRows
private theorem box27686_28_gram420_left_eq : splitChild? row27686Orientation.signs box27686_28_gram410_right 0 0 1 7 (-85142843986939) false = box27686_28_gram420_left := by decide +kernel

private def box27686_28_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram410_right 0 0 1 7 (-85142843986939) true).map Grid.toRows)
private def box27686_28_gram420_right : Option (Grid 12) := box27686_28_gram420_rightRows.map Grid.ofRows
private theorem box27686_28_gram420_right_eq : splitChild? row27686Orientation.signs box27686_28_gram410_right 0 0 1 7 (-85142843986939) true = box27686_28_gram420_right := by decide +kernel

private def box27686_28_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram420_left.bind (run row27686Orientation.signs 19 0x8173874181738741849398408493847184738073985395438571327087a3a371537143717031))).map Grid.toRows)
private def box27686_28_gram421_run0 : Option (Grid 12) := box27686_28_gram421_run0Rows.map Grid.ofRows
private theorem box27686_28_gram421_run0_eq : (box27686_28_gram420_left.bind (run row27686Orientation.signs 19 0x8173874181738741849398408493847184738073985395438571327087a3a371537143717031)) = box27686_28_gram421_run0 := by decide +kernel

private theorem box27686_28_gram421_run : box27686_28_gram420_left.bind (run row27686Orientation.signs 19 0x8173874181738741849398408493847184738073985395438571327087a3a371537143717031) = box27686_28_gram421_run0 :=
  box27686_28_gram421_run0_eq

private def box27686_28_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram421_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram421_left : Option (Grid 12) := box27686_28_gram421_leftRows.map Grid.ofRows
private theorem box27686_28_gram421_left_eq : splitChild? row27686Orientation.signs box27686_28_gram421_run0 0 0 1 10 (107688636678228) false = box27686_28_gram421_left := by decide +kernel

private def box27686_28_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram421_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram421_right : Option (Grid 12) := box27686_28_gram421_rightRows.map Grid.ofRows
private theorem box27686_28_gram421_right_eq : splitChild? row27686Orientation.signs box27686_28_gram421_run0 0 0 1 10 (107688636678228) true = box27686_28_gram421_right := by decide +kernel

private def box27686_28_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram421_left.bind (run row27686Orientation.signs 17 0x7193978387a1819098109174978390839873807387a18091973191749783817387a1))).map Grid.toRows)
private def box27686_28_gram422_run0 : Option (Grid 12) := box27686_28_gram422_run0Rows.map Grid.ofRows
private theorem box27686_28_gram422_run0_eq : (box27686_28_gram421_left.bind (run row27686Orientation.signs 17 0x7193978387a1819098109174978390839873807387a18091973191749783817387a1)) = box27686_28_gram422_run0 := by decide +kernel

private theorem box27686_28_gram422_run : box27686_28_gram421_left.bind (run row27686Orientation.signs 17 0x7193978387a1819098109174978390839873807387a18091973191749783817387a1) = box27686_28_gram422_run0 :=
  box27686_28_gram422_run0_eq

def box27686_28_gram422 : Tree 12 := .close 17 0x7193978387a1819098109174978390839873807387a18091973191749783817387a1
private theorem box27686_28_gram422_checked : box27686_28_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram421_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram422_run (by decide +kernel)

private def box27686_28_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram421_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b781b398b198b7859873b573857387a19731b398b7949174b193b783978398739173817387a1857187419731b398917497839873817387a1874197319174817387a1874197835273817384715371874187a375a184a1a471a371))).map Grid.toRows)
private def box27686_28_gram423_run0 : Option (Grid 12) := box27686_28_gram423_run0Rows.map Grid.ofRows
private theorem box27686_28_gram423_run0_eq : (box27686_28_gram421_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b781b398b198b7859873b573857387a19731b398b7949174b193b783978398739173817387a1857187419731b398917497839873817387a1874197319174817387a1874197835273817384715371874187a375a184a1a471a371)) = box27686_28_gram423_run0 := by decide +kernel

private def box27686_28_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram423_run0.bind (run row27686Orientation.signs 18 0x52b6b265b573b273b753b781b398b198b7859873b573857387a19731b398b7949174b193))).map Grid.toRows)
private def box27686_28_gram423_run32 : Option (Grid 12) := box27686_28_gram423_run32Rows.map Grid.ofRows
private theorem box27686_28_gram423_run32_eq : (box27686_28_gram423_run0.bind (run row27686Orientation.signs 18 0x52b6b265b573b273b753b781b398b198b7859873b573857387a19731b398b7949174b193)) = box27686_28_gram423_run32 := by decide +kernel

private theorem box27686_28_gram423_run : box27686_28_gram421_right.bind (run row27686Orientation.signs 50 0x52b6b265b573b273b753b781b398b198b7859873b573857387a19731b398b7949174b193b783978398739173817387a1857187419731b398917497839873817387a1874197319174817387a1874197835273817384715371874187a375a184a1a471a371) = box27686_28_gram423_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x52b6b265b573b273b753b781b398b198b7859873b573857387a19731b398b7949174b193b783978398739173817387a1857187419731b398917497839873817387a1874197319174817387a1874197835273817384715371874187a375a184a1a471a371 box27686_28_gram423_run0_eq (box27686_28_gram423_run32_eq)

def box27686_28_gram423 : Tree 12 := .close 50 0x52b6b265b573b273b753b781b398b198b7859873b573857387a19731b398b7949174b193b783978398739173817387a1857187419731b398917497839873817387a1874197319174817387a1874197835273817384715371874187a375a184a1a471a371
private theorem box27686_28_gram423_checked : box27686_28_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram421_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram423_run (by decide +kernel)

def box27686_28_gram421 : Tree 12 := .split 19 0x8173874181738741849398408493847184738073985395438571327087a3a371537143717031 1 10 (107688636678228) box27686_28_gram422 box27686_28_gram423
private theorem box27686_28_gram421_checked : box27686_28_gram421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram420_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram421_run box27686_28_gram421_left_eq box27686_28_gram421_right_eq box27686_28_gram422_checked box27686_28_gram423_checked

private def box27686_28_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram420_right.bind (run row27686Orientation.signs 26 0x87418493217398402130321084938471984021303210849384738173217380739853954385714031327087a3a371537143717031))).map Grid.toRows)
private def box27686_28_gram424_run0 : Option (Grid 12) := box27686_28_gram424_run0Rows.map Grid.ofRows
private theorem box27686_28_gram424_run0_eq : (box27686_28_gram420_right.bind (run row27686Orientation.signs 26 0x87418493217398402130321084938471984021303210849384738173217380739853954385714031327087a3a371537143717031)) = box27686_28_gram424_run0 := by decide +kernel

private theorem box27686_28_gram424_run : box27686_28_gram420_right.bind (run row27686Orientation.signs 26 0x87418493217398402130321084938471984021303210849384738173217380739853954385714031327087a3a371537143717031) = box27686_28_gram424_run0 :=
  box27686_28_gram424_run0_eq

private def box27686_28_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram424_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram424_left : Option (Grid 12) := box27686_28_gram424_leftRows.map Grid.ofRows
private theorem box27686_28_gram424_left_eq : splitChild? row27686Orientation.signs box27686_28_gram424_run0 0 0 1 10 (107688636678228) false = box27686_28_gram424_left := by decide +kernel

private def box27686_28_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram424_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram424_right : Option (Grid 12) := box27686_28_gram424_rightRows.map Grid.ofRows
private theorem box27686_28_gram424_right_eq : splitChild? row27686Orientation.signs box27686_28_gram424_run0 0 0 1 10 (107688636678228) true = box27686_28_gram424_right := by decide +kernel

private def box27686_28_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram424_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a5a685a97495749783987395738573a653635287a196a185a197318621321096b886a561a5917498a3978385738273527381732173a653635287a18741a94098402130632032105273817321738073605287a184a154715371874121303210a675a983527381732173a073507387a175a184a1a471a37121303210))).map Grid.toRows)
private def box27686_28_gram425_run0 : Option (Grid 12) := box27686_28_gram425_run0Rows.map Grid.ofRows
private theorem box27686_28_gram425_run0_eq : (box27686_28_gram424_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a5a685a97495749783987395738573a653635287a196a185a197318621321096b886a561a5917498a3978385738273527381732173a653635287a18741a94098402130632032105273817321738073605287a184a154715371874121303210a675a983527381732173a073507387a175a184a1a471a37121303210)) = box27686_28_gram425_run0 := by decide +kernel

private def box27686_28_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram425_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a5a685a97495749783987395738573a653635287a196a185a197318621321096b886a561a5917498a3978385738273527381732173a653635287a1))).map Grid.toRows)
private def box27686_28_gram425_run32 : Option (Grid 12) := box27686_28_gram425_run32Rows.map Grid.ofRows
private theorem box27686_28_gram425_run32_eq : (box27686_28_gram425_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a5a685a97495749783987395738573a653635287a196a185a197318621321096b886a561a5917498a3978385738273527381732173a653635287a1)) = box27686_28_gram425_run32 := by decide +kernel

private def box27686_28_gram425_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram425_run32.bind (run row27686Orientation.signs 2 0x63b996b8))).map Grid.toRows)
private def box27686_28_gram425_run64 : Option (Grid 12) := box27686_28_gram425_run64Rows.map Grid.ofRows
private theorem box27686_28_gram425_run64_eq : (box27686_28_gram425_run32.bind (run row27686Orientation.signs 2 0x63b996b8)) = box27686_28_gram425_run64 := by decide +kernel

private theorem box27686_28_gram425_run : box27686_28_gram424_left.bind (run row27686Orientation.signs 66 0x63b996b8b39898b696a5a685a97495749783987395738573a653635287a196a185a197318621321096b886a561a5917498a3978385738273527381732173a653635287a18741a94098402130632032105273817321738073605287a184a154715371874121303210a675a983527381732173a073507387a175a184a1a471a37121303210) = box27686_28_gram425_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x63b996b8b39898b696a5a685a97495749783987395738573a653635287a196a185a197318621321096b886a561a5917498a3978385738273527381732173a653635287a18741a94098402130632032105273817321738073605287a184a154715371874121303210a675a983527381732173a073507387a175a184a1a471a37121303210 box27686_28_gram425_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x63b996b8b39898b696a5a685a97495749783987395738573a653635287a196a185a197318621321096b886a561a5917498a3978385738273527381732173a653635287a1 box27686_28_gram425_run32_eq (box27686_28_gram425_run64_eq))

def box27686_28_gram425 : Tree 12 := .close 66 0x63b996b8b39898b696a5a685a97495749783987395738573a653635287a196a185a197318621321096b886a561a5917498a3978385738273527381732173a653635287a18741a94098402130632032105273817321738073605287a184a154715371874121303210a675a983527381732173a073507387a175a184a1a471a37121303210
private theorem box27686_28_gram425_checked : box27686_28_gram425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram424_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram425_run (by decide +kernel)

private def box27686_28_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram424_right.bind (run row27686Orientation.signs 22 0xa6757632635263203210527321736052547153712130321087a352732173507387a175a1a471a37121303210))).map Grid.toRows)
private def box27686_28_gram426_run0 : Option (Grid 12) := box27686_28_gram426_run0Rows.map Grid.ofRows
private theorem box27686_28_gram426_run0_eq : (box27686_28_gram424_right.bind (run row27686Orientation.signs 22 0xa6757632635263203210527321736052547153712130321087a352732173507387a175a1a471a37121303210)) = box27686_28_gram426_run0 := by decide +kernel

private theorem box27686_28_gram426_run : box27686_28_gram424_right.bind (run row27686Orientation.signs 22 0xa6757632635263203210527321736052547153712130321087a352732173507387a175a1a471a37121303210) = box27686_28_gram426_run0 :=
  box27686_28_gram426_run0_eq

private def box27686_28_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram426_run0 0 0 3 7 (-8448877442674) false).map Grid.toRows)
private def box27686_28_gram426_left : Option (Grid 12) := box27686_28_gram426_leftRows.map Grid.ofRows
private theorem box27686_28_gram426_left_eq : splitChild? row27686Orientation.signs box27686_28_gram426_run0 0 0 3 7 (-8448877442674) false = box27686_28_gram426_left := by decide +kernel

private def box27686_28_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram426_run0 0 0 3 7 (-8448877442674) true).map Grid.toRows)
private def box27686_28_gram426_right : Option (Grid 12) := box27686_28_gram426_rightRows.map Grid.ofRows
private theorem box27686_28_gram426_right_eq : splitChild? row27686Orientation.signs box27686_28_gram426_run0 0 0 3 7 (-8448877442674) true = box27686_28_gram426_right := by decide +kernel

private def box27686_28_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram426_left.bind (run row27686Orientation.signs 32 0xa9659574a69397539562635263719650321096b892a390a39573a2735273217396a18621a9409840321061a59574917497838273817321738073a6536352605287a18471321087a38493a983527381732173a0735073a371537143717031))).map Grid.toRows)
private def box27686_28_gram427_run0 : Option (Grid 12) := box27686_28_gram427_run0Rows.map Grid.ofRows
private theorem box27686_28_gram427_run0_eq : (box27686_28_gram426_left.bind (run row27686Orientation.signs 32 0xa9659574a69397539562635263719650321096b892a390a39573a2735273217396a18621a9409840321061a59574917497838273817321738073a6536352605287a18471321087a38493a983527381732173a0735073a371537143717031)) = box27686_28_gram427_run0 := by decide +kernel

private def box27686_28_gram427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram427_run0.bind (run row27686Orientation.signs 15 0xa9659574a69397539562635263719650321096b892a390a39573a2735273))).map Grid.toRows)
private def box27686_28_gram427_run32 : Option (Grid 12) := box27686_28_gram427_run32Rows.map Grid.ofRows
private theorem box27686_28_gram427_run32_eq : (box27686_28_gram427_run0.bind (run row27686Orientation.signs 15 0xa9659574a69397539562635263719650321096b892a390a39573a2735273)) = box27686_28_gram427_run32 := by decide +kernel

private theorem box27686_28_gram427_run : box27686_28_gram426_left.bind (run row27686Orientation.signs 47 0xa9659574a69397539562635263719650321096b892a390a39573a2735273217396a18621a9409840321061a59574917497838273817321738073a6536352605287a18471321087a38493a983527381732173a0735073a371537143717031) = box27686_28_gram427_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xa9659574a69397539562635263719650321096b892a390a39573a2735273217396a18621a9409840321061a59574917497838273817321738073a6536352605287a18471321087a38493a983527381732173a0735073a371537143717031 box27686_28_gram427_run0_eq (box27686_28_gram427_run32_eq)

def box27686_28_gram427 : Tree 12 := .close 47 0xa9659574a69397539562635263719650321096b892a390a39573a2735273217396a18621a9409840321061a59574917497838273817321738073a6536352605287a18471321087a38493a983527381732173a0735073a371537143717031
private theorem box27686_28_gram427_checked : box27686_28_gram427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram426_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram427_run (by decide +kernel)

private def box27686_28_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram426_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a5957498a397839573a653635287a196a18621a940984086b996b861a5917496a390a39783987382735273817321738073a653635296a184718741973140318621a9409840321061a587a382a38493a983a2738273527381732173a073a6539143a371637143717031))).map Grid.toRows)
private def box27686_28_gram428_run0 : Option (Grid 12) := box27686_28_gram428_run0Rows.map Grid.ofRows
private theorem box27686_28_gram428_run0_eq : (box27686_28_gram426_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a5957498a397839573a653635287a196a18621a940984086b996b861a5917496a390a39783987382735273817321738073a653635296a184718741973140318621a9409840321061a587a382a38493a983a2738273527381732173a073a6539143a371637143717031)) = box27686_28_gram428_run0 := by decide +kernel

private def box27686_28_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram428_run0.bind (run row27686Orientation.signs 25 0x63b996b8b39898b696a5957498a397839573a653635287a196a18621a940984086b996b861a5917496a390a3978398738273))).map Grid.toRows)
private def box27686_28_gram428_run32 : Option (Grid 12) := box27686_28_gram428_run32Rows.map Grid.ofRows
private theorem box27686_28_gram428_run32_eq : (box27686_28_gram428_run0.bind (run row27686Orientation.signs 25 0x63b996b8b39898b696a5957498a397839573a653635287a196a18621a940984086b996b861a5917496a390a3978398738273)) = box27686_28_gram428_run32 := by decide +kernel

private theorem box27686_28_gram428_run : box27686_28_gram426_right.bind (run row27686Orientation.signs 57 0x63b996b8b39898b696a5957498a397839573a653635287a196a18621a940984086b996b861a5917496a390a39783987382735273817321738073a653635296a184718741973140318621a9409840321061a587a382a38493a983a2738273527381732173a073a6539143a371637143717031) = box27686_28_gram428_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x63b996b8b39898b696a5957498a397839573a653635287a196a18621a940984086b996b861a5917496a390a39783987382735273817321738073a653635296a184718741973140318621a9409840321061a587a382a38493a983a2738273527381732173a073a6539143a371637143717031 box27686_28_gram428_run0_eq (box27686_28_gram428_run32_eq)

def box27686_28_gram428 : Tree 12 := .close 57 0x63b996b8b39898b696a5957498a397839573a653635287a196a18621a940984086b996b861a5917496a390a39783987382735273817321738073a653635296a184718741973140318621a9409840321061a587a382a38493a983a2738273527381732173a073a6539143a371637143717031
private theorem box27686_28_gram428_checked : box27686_28_gram428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram426_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram428_run (by decide +kernel)

def box27686_28_gram426 : Tree 12 := .split 22 0xa6757632635263203210527321736052547153712130321087a352732173507387a175a1a471a37121303210 3 7 (-8448877442674) box27686_28_gram427 box27686_28_gram428
private theorem box27686_28_gram426_checked : box27686_28_gram426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram424_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram426_run box27686_28_gram426_left_eq box27686_28_gram426_right_eq box27686_28_gram427_checked box27686_28_gram428_checked

def box27686_28_gram424 : Tree 12 := .split 26 0x87418493217398402130321084938471984021303210849384738173217380739853954385714031327087a3a371537143717031 1 10 (107688636678228) box27686_28_gram425 box27686_28_gram426
private theorem box27686_28_gram424_checked : box27686_28_gram424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram420_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram424_run box27686_28_gram424_left_eq box27686_28_gram424_right_eq box27686_28_gram425_checked box27686_28_gram426_checked

def box27686_28_gram420 : Tree 12 := .split 0 0x0 1 7 (-85142843986939) box27686_28_gram421 box27686_28_gram424
private theorem box27686_28_gram420_checked : box27686_28_gram420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram410_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram420_run box27686_28_gram420_left_eq box27686_28_gram420_right_eq box27686_28_gram421_checked box27686_28_gram424_checked

def box27686_28_gram410 : Tree 12 := .split 5 0x9541437575a154a1a471 3 7 (-14329785043531) box27686_28_gram411 box27686_28_gram420
theorem box27686_28_gram410_checked : box27686_28_gram410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram404_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram410_run box27686_28_gram410_left_eq box27686_28_gram410_right_eq box27686_28_gram411_checked box27686_28_gram420_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
