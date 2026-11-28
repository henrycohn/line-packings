module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram349_run : box27686_29_gram339_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram339_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram339_right

private def box27686_29_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram339_right 0 0 3 7 (-49098877097051) false).map Grid.toRows)
private def box27686_29_gram349_left : Option (Grid 12) := box27686_29_gram349_leftRows.map Grid.ofRows
private theorem box27686_29_gram349_left_eq : splitChild? row27686Orientation.signs box27686_29_gram339_right 0 0 3 7 (-49098877097051) false = box27686_29_gram349_left := by decide +kernel

private def box27686_29_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram339_right 0 0 3 7 (-49098877097051) true).map Grid.toRows)
private def box27686_29_gram349_right : Option (Grid 12) := box27686_29_gram349_rightRows.map Grid.ofRows
private theorem box27686_29_gram349_right_eq : splitChild? row27686Orientation.signs box27686_29_gram339_right 0 0 3 7 (-49098877097051) true = box27686_29_gram349_right := by decide +kernel

private def box27686_29_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram349_left.bind (run row27686Orientation.signs 19 0x1073703232717321213032102173713221303210217321303210217332702130703270313270))).map Grid.toRows)
private def box27686_29_gram350_run0 : Option (Grid 12) := box27686_29_gram350_run0Rows.map Grid.ofRows
private theorem box27686_29_gram350_run0_eq : (box27686_29_gram349_left.bind (run row27686Orientation.signs 19 0x1073703232717321213032102173713221303210217321303210217332702130703270313270)) = box27686_29_gram350_run0 := by decide +kernel

private theorem box27686_29_gram350_run : box27686_29_gram349_left.bind (run row27686Orientation.signs 19 0x1073703232717321213032102173713221303210217321303210217332702130703270313270) = box27686_29_gram350_run0 :=
  box27686_29_gram350_run0_eq

def box27686_29_gram350 : Tree 12 := .close 19 0x1073703232717321213032102173713221303210217321303210217332702130703270313270
private theorem box27686_29_gram350_checked : box27686_29_gram350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram349_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram350_run (by decide +kernel)

private def box27686_29_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram349_right.bind (run row27686Orientation.signs 32 0x4372423143724231213032102173437242312130321043a72173a471a371213032102173713221303210217321303210217321303210217321303210217321303270))).map Grid.toRows)
private def box27686_29_gram351_run0 : Option (Grid 12) := box27686_29_gram351_run0Rows.map Grid.ofRows
private theorem box27686_29_gram351_run0_eq : (box27686_29_gram349_right.bind (run row27686Orientation.signs 32 0x4372423143724231213032102173437242312130321043a72173a471a371213032102173713221303210217321303210217321303210217321303210217321303270)) = box27686_29_gram351_run0 := by decide +kernel

private def box27686_29_gram351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram351_run0.bind (run row27686Orientation.signs 1 0x4372))).map Grid.toRows)
private def box27686_29_gram351_run32 : Option (Grid 12) := box27686_29_gram351_run32Rows.map Grid.ofRows
private theorem box27686_29_gram351_run32_eq : (box27686_29_gram351_run0.bind (run row27686Orientation.signs 1 0x4372)) = box27686_29_gram351_run32 := by decide +kernel

private theorem box27686_29_gram351_run : box27686_29_gram349_right.bind (run row27686Orientation.signs 33 0x4372423143724231213032102173437242312130321043a72173a471a371213032102173713221303210217321303210217321303210217321303210217321303270) = box27686_29_gram351_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x4372423143724231213032102173437242312130321043a72173a471a371213032102173713221303210217321303210217321303210217321303210217321303270 box27686_29_gram351_run0_eq (box27686_29_gram351_run32_eq)

private def box27686_29_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram351_run32 0 0 1 10 (96827986068339) false).map Grid.toRows)
private def box27686_29_gram351_left : Option (Grid 12) := box27686_29_gram351_leftRows.map Grid.ofRows
private theorem box27686_29_gram351_left_eq : splitChild? row27686Orientation.signs box27686_29_gram351_run32 0 0 1 10 (96827986068339) false = box27686_29_gram351_left := by decide +kernel

private def box27686_29_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram351_run32 0 0 1 10 (96827986068339) true).map Grid.toRows)
private def box27686_29_gram351_right : Option (Grid 12) := box27686_29_gram351_rightRows.map Grid.ofRows
private theorem box27686_29_gram351_right_eq : splitChild? row27686Orientation.signs box27686_29_gram351_run32 0 0 1 10 (96827986068339) true = box27686_29_gram351_right := by decide +kernel

private def box27686_29_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram351_left.bind (run row27686Orientation.signs 3 0x213032102173))).map Grid.toRows)
private def box27686_29_gram352_run0 : Option (Grid 12) := box27686_29_gram352_run0Rows.map Grid.ofRows
private theorem box27686_29_gram352_run0_eq : (box27686_29_gram351_left.bind (run row27686Orientation.signs 3 0x213032102173)) = box27686_29_gram352_run0 := by decide +kernel

private theorem box27686_29_gram352_run : box27686_29_gram351_left.bind (run row27686Orientation.signs 3 0x213032102173) = box27686_29_gram352_run0 :=
  box27686_29_gram352_run0_eq

private def box27686_29_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram352_run0 0 0 3 7 (-37352136240708) false).map Grid.toRows)
private def box27686_29_gram352_left : Option (Grid 12) := box27686_29_gram352_leftRows.map Grid.ofRows
private theorem box27686_29_gram352_left_eq : splitChild? row27686Orientation.signs box27686_29_gram352_run0 0 0 3 7 (-37352136240708) false = box27686_29_gram352_left := by decide +kernel

private def box27686_29_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram352_run0 0 0 3 7 (-37352136240708) true).map Grid.toRows)
private def box27686_29_gram352_right : Option (Grid 12) := box27686_29_gram352_rightRows.map Grid.ofRows
private theorem box27686_29_gram352_right_eq : splitChild? row27686Orientation.signs box27686_29_gram352_run0 0 0 3 7 (-37352136240708) true = box27686_29_gram352_right := by decide +kernel

private def box27686_29_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram352_left.bind (run row27686Orientation.signs 8 0x31747132437173212130321021737132))).map Grid.toRows)
private def box27686_29_gram353_run0 : Option (Grid 12) := box27686_29_gram353_run0Rows.map Grid.ofRows
private theorem box27686_29_gram353_run0_eq : (box27686_29_gram352_left.bind (run row27686Orientation.signs 8 0x31747132437173212130321021737132)) = box27686_29_gram353_run0 := by decide +kernel

private theorem box27686_29_gram353_run : box27686_29_gram352_left.bind (run row27686Orientation.signs 8 0x31747132437173212130321021737132) = box27686_29_gram353_run0 :=
  box27686_29_gram353_run0_eq

def box27686_29_gram353 : Tree 12 := .close 8 0x31747132437173212130321021737132
private theorem box27686_29_gram353_checked : box27686_29_gram353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram352_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram353_run (by decide +kernel)

private def box27686_29_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram352_right.bind (run row27686Orientation.signs 32 0x9083a273527381732173a07380737132703287a175a18471a37153714371403198402130321075a3849390838173217380739143713287a1984021303210849381732173713287a18471a3714371a2717031403198402130321081732173807387a18173713287a175a121303210849381732173713287a12130321081732173713287a19840213063203210849381732173807360727132703287a18471437170312130321081732173713287a12130321081732173713287a121303210a2738173217387a17132))).map Grid.toRows)
private def box27686_29_gram354_run0 : Option (Grid 12) := box27686_29_gram354_run0Rows.map Grid.ofRows
private theorem box27686_29_gram354_run0_eq : (box27686_29_gram352_right.bind (run row27686Orientation.signs 32 0x9083a273527381732173a07380737132703287a175a18471a37153714371403198402130321075a3849390838173217380739143713287a1984021303210849381732173713287a18471a3714371a2717031403198402130321081732173807387a18173713287a175a121303210849381732173713287a12130321081732173713287a19840213063203210849381732173807360727132703287a18471437170312130321081732173713287a12130321081732173713287a121303210a2738173217387a17132)) = box27686_29_gram354_run0 := by decide +kernel

private def box27686_29_gram354_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram354_run0.bind (run row27686Orientation.signs 32 0x9083a273527381732173a07380737132703287a175a18471a37153714371403198402130321075a3849390838173217380739143713287a1984021303210849381732173713287a18471a3714371a2717031403198402130321081732173807387a18173713287a175a121303210849381732173713287a12130321081732173713287a198402130))).map Grid.toRows)
private def box27686_29_gram354_run32 : Option (Grid 12) := box27686_29_gram354_run32Rows.map Grid.ofRows
private theorem box27686_29_gram354_run32_eq : (box27686_29_gram354_run0.bind (run row27686Orientation.signs 32 0x9083a273527381732173a07380737132703287a175a18471a37153714371403198402130321075a3849390838173217380739143713287a1984021303210849381732173713287a18471a3714371a2717031403198402130321081732173807387a18173713287a175a121303210849381732173713287a12130321081732173713287a198402130)) = box27686_29_gram354_run32 := by decide +kernel

private def box27686_29_gram354_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram354_run32.bind (run row27686Orientation.signs 32 0x9083a273527381732173a07380737132703287a175a18471a37153714371403198402130321075a3849390838173217380739143713287a1984021303210849381732173713287a1))).map Grid.toRows)
private def box27686_29_gram354_run64 : Option (Grid 12) := box27686_29_gram354_run64Rows.map Grid.ofRows
private theorem box27686_29_gram354_run64_eq : (box27686_29_gram354_run32.bind (run row27686Orientation.signs 32 0x9083a273527381732173a07380737132703287a175a18471a37153714371403198402130321075a3849390838173217380739143713287a1984021303210849381732173713287a1)) = box27686_29_gram354_run64 := by decide +kernel

private def box27686_29_gram354_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram354_run64.bind (run row27686Orientation.signs 4 0x9083a27352738173))).map Grid.toRows)
private def box27686_29_gram354_run96 : Option (Grid 12) := box27686_29_gram354_run96Rows.map Grid.ofRows
private theorem box27686_29_gram354_run96_eq : (box27686_29_gram354_run64.bind (run row27686Orientation.signs 4 0x9083a27352738173)) = box27686_29_gram354_run96 := by decide +kernel

private theorem box27686_29_gram354_run : box27686_29_gram352_right.bind (run row27686Orientation.signs 100 0x9083a273527381732173a07380737132703287a175a18471a37153714371403198402130321075a3849390838173217380739143713287a1984021303210849381732173713287a18471a3714371a2717031403198402130321081732173807387a18173713287a175a121303210849381732173713287a12130321081732173713287a19840213063203210849381732173807360727132703287a18471437170312130321081732173713287a12130321081732173713287a121303210a2738173217387a17132) = box27686_29_gram354_run96 :=
  run_from_eq row27686Orientation.signs 32 68 0x9083a273527381732173a07380737132703287a175a18471a37153714371403198402130321075a3849390838173217380739143713287a1984021303210849381732173713287a18471a3714371a2717031403198402130321081732173807387a18173713287a175a121303210849381732173713287a12130321081732173713287a19840213063203210849381732173807360727132703287a18471437170312130321081732173713287a12130321081732173713287a121303210a2738173217387a17132 box27686_29_gram354_run0_eq (run_from_eq row27686Orientation.signs 32 36 0x9083a273527381732173a07380737132703287a175a18471a37153714371403198402130321075a3849390838173217380739143713287a1984021303210849381732173713287a18471a3714371a2717031403198402130321081732173807387a18173713287a175a121303210849381732173713287a12130321081732173713287a198402130 box27686_29_gram354_run32_eq (run_from_eq row27686Orientation.signs 32 4 0x9083a273527381732173a07380737132703287a175a18471a37153714371403198402130321075a3849390838173217380739143713287a1984021303210849381732173713287a1 box27686_29_gram354_run64_eq (box27686_29_gram354_run96_eq)))

private def box27686_29_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram354_run96 0 0 1 10 (85577842500922) false).map Grid.toRows)
private def box27686_29_gram354_left : Option (Grid 12) := box27686_29_gram354_leftRows.map Grid.ofRows
private theorem box27686_29_gram354_left_eq : splitChild? row27686Orientation.signs box27686_29_gram354_run96 0 0 1 10 (85577842500922) false = box27686_29_gram354_left := by decide +kernel

private def box27686_29_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram354_run96 0 0 1 10 (85577842500922) true).map Grid.toRows)
private def box27686_29_gram354_right : Option (Grid 12) := box27686_29_gram354_rightRows.map Grid.ofRows
private theorem box27686_29_gram354_right_eq : splitChild? row27686Orientation.signs box27686_29_gram354_run96 0 0 1 10 (85577842500922) true = box27686_29_gram354_right := by decide +kernel

private def box27686_29_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram354_left.bind (run row27686Orientation.signs 32 0x6395639495746493549397536492647295626352763296a154a1a691a98197314231a6216321a94098409140921061a996b8a68595749174978392839083a2738273527381738073a6536352615287a185a1a981a4718471a3715371437197318621a021a94098409140321091748493a98397839083a2738273527381732173a07380736152713287a175a184a152a18571a471a37153714371a271974170314031a0219840914021303210))).map Grid.toRows)
private def box27686_29_gram355_run0 : Option (Grid 12) := box27686_29_gram355_run0Rows.map Grid.ofRows
private theorem box27686_29_gram355_run0_eq : (box27686_29_gram354_left.bind (run row27686Orientation.signs 32 0x6395639495746493549397536492647295626352763296a154a1a691a98197314231a6216321a94098409140921061a996b8a68595749174978392839083a2738273527381738073a6536352615287a185a1a981a4718471a3715371437197318621a021a94098409140321091748493a98397839083a2738273527381732173a07380736152713287a175a184a152a18571a471a37153714371a271974170314031a0219840914021303210)) = box27686_29_gram355_run0 := by decide +kernel

private def box27686_29_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram355_run0.bind (run row27686Orientation.signs 32 0x6395639495746493549397536492647295626352763296a154a1a691a98197314231a6216321a94098409140921061a996b8a68595749174978392839083a2738273527381738073a6536352615287a185a1a981a4718471a3715371437197318621a021a940984091403210))).map Grid.toRows)
private def box27686_29_gram355_run32 : Option (Grid 12) := box27686_29_gram355_run32Rows.map Grid.ofRows
private theorem box27686_29_gram355_run32_eq : (box27686_29_gram355_run0.bind (run row27686Orientation.signs 32 0x6395639495746493549397536492647295626352763296a154a1a691a98197314231a6216321a94098409140921061a996b8a68595749174978392839083a2738273527381738073a6536352615287a185a1a981a4718471a3715371437197318621a021a940984091403210)) = box27686_29_gram355_run32 := by decide +kernel

private def box27686_29_gram355_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram355_run32.bind (run row27686Orientation.signs 22 0x6395639495746493549397536492647295626352763296a154a1a691a98197314231a6216321a94098409140))).map Grid.toRows)
private def box27686_29_gram355_run64 : Option (Grid 12) := box27686_29_gram355_run64Rows.map Grid.ofRows
private theorem box27686_29_gram355_run64_eq : (box27686_29_gram355_run32.bind (run row27686Orientation.signs 22 0x6395639495746493549397536492647295626352763296a154a1a691a98197314231a6216321a94098409140)) = box27686_29_gram355_run64 := by decide +kernel

private theorem box27686_29_gram355_run : box27686_29_gram354_left.bind (run row27686Orientation.signs 86 0x6395639495746493549397536492647295626352763296a154a1a691a98197314231a6216321a94098409140921061a996b8a68595749174978392839083a2738273527381738073a6536352615287a185a1a981a4718471a3715371437197318621a021a94098409140321091748493a98397839083a2738273527381732173a07380736152713287a175a184a152a18571a471a37153714371a271974170314031a0219840914021303210) = box27686_29_gram355_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x6395639495746493549397536492647295626352763296a154a1a691a98197314231a6216321a94098409140921061a996b8a68595749174978392839083a2738273527381738073a6536352615287a185a1a981a4718471a3715371437197318621a021a94098409140321091748493a98397839083a2738273527381732173a07380736152713287a175a184a152a18571a471a37153714371a271974170314031a0219840914021303210 box27686_29_gram355_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x6395639495746493549397536492647295626352763296a154a1a691a98197314231a6216321a94098409140921061a996b8a68595749174978392839083a2738273527381738073a6536352615287a185a1a981a4718471a3715371437197318621a021a940984091403210 box27686_29_gram355_run32_eq (box27686_29_gram355_run64_eq))

def box27686_29_gram355 : Tree 12 := .close 86 0x6395639495746493549397536492647295626352763296a154a1a691a98197314231a6216321a94098409140921061a996b8a68595749174978392839083a2738273527381738073a6536352615287a185a1a981a4718471a3715371437197318621a021a94098409140321091748493a98397839083a2738273527381732173a07380736152713287a175a184a152a18571a471a37153714371a271974170314031a0219840914021303210
private theorem box27686_29_gram355_checked : box27686_29_gram355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram354_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram355_run (by decide +kernel)

private def box27686_29_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram354_right.bind (run row27686Orientation.signs 31 0x63b996b8b39898b696a1a6218621a9409840914096b8a98382738173a0738073a6536352615287a1a4718471a37153718621827352738173615287a175a1))).map Grid.toRows)
private def box27686_29_gram356_run0 : Option (Grid 12) := box27686_29_gram356_run0Rows.map Grid.ofRows
private theorem box27686_29_gram356_run0_eq : (box27686_29_gram354_right.bind (run row27686Orientation.signs 31 0x63b996b8b39898b696a1a6218621a9409840914096b8a98382738173a0738073a6536352615287a1a4718471a37153718621827352738173615287a175a1)) = box27686_29_gram356_run0 := by decide +kernel

private theorem box27686_29_gram356_run : box27686_29_gram354_right.bind (run row27686Orientation.signs 31 0x63b996b8b39898b696a1a6218621a9409840914096b8a98382738173a0738073a6536352615287a1a4718471a37153718621827352738173615287a175a1) = box27686_29_gram356_run0 :=
  box27686_29_gram356_run0_eq

def box27686_29_gram356 : Tree 12 := .close 31 0x63b996b8b39898b696a1a6218621a9409840914096b8a98382738173a0738073a6536352615287a1a4718471a37153718621827352738173615287a175a1
private theorem box27686_29_gram356_checked : box27686_29_gram356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram354_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram356_run (by decide +kernel)

def box27686_29_gram354 : Tree 12 := .split 100 0x9083a273527381732173a07380737132703287a175a18471a37153714371403198402130321075a3849390838173217380739143713287a1984021303210849381732173713287a18471a3714371a2717031403198402130321081732173807387a18173713287a175a121303210849381732173713287a12130321081732173713287a19840213063203210849381732173807360727132703287a18471437170312130321081732173713287a12130321081732173713287a121303210a2738173217387a17132 1 10 (85577842500922) box27686_29_gram355 box27686_29_gram356
private theorem box27686_29_gram354_checked : box27686_29_gram354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram352_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram354_run box27686_29_gram354_left_eq box27686_29_gram354_right_eq box27686_29_gram355_checked box27686_29_gram356_checked

def box27686_29_gram352 : Tree 12 := .split 3 0x213032102173 3 7 (-37352136240708) box27686_29_gram353 box27686_29_gram354
private theorem box27686_29_gram352_checked : box27686_29_gram352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram351_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram352_run box27686_29_gram352_left_eq box27686_29_gram352_right_eq box27686_29_gram353_checked box27686_29_gram354_checked

private def box27686_29_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram351_right.bind (run row27686Orientation.signs 3 0x213032102173))).map Grid.toRows)
private def box27686_29_gram357_run0 : Option (Grid 12) := box27686_29_gram357_run0Rows.map Grid.ofRows
private theorem box27686_29_gram357_run0_eq : (box27686_29_gram351_right.bind (run row27686Orientation.signs 3 0x213032102173)) = box27686_29_gram357_run0 := by decide +kernel

private theorem box27686_29_gram357_run : box27686_29_gram351_right.bind (run row27686Orientation.signs 3 0x213032102173) = box27686_29_gram357_run0 :=
  box27686_29_gram357_run0_eq

private def box27686_29_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram357_run0 0 0 3 7 (-37352136240708) false).map Grid.toRows)
private def box27686_29_gram357_left : Option (Grid 12) := box27686_29_gram357_leftRows.map Grid.ofRows
private theorem box27686_29_gram357_left_eq : splitChild? row27686Orientation.signs box27686_29_gram357_run0 0 0 3 7 (-37352136240708) false = box27686_29_gram357_left := by decide +kernel

private def box27686_29_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram357_run0 0 0 3 7 (-37352136240708) true).map Grid.toRows)
private def box27686_29_gram357_right : Option (Grid 12) := box27686_29_gram357_rightRows.map Grid.ofRows
private theorem box27686_29_gram357_right_eq : splitChild? row27686Orientation.signs box27686_29_gram357_run0 0 0 3 7 (-37352136240708) true = box27686_29_gram357_right := by decide +kernel

private def box27686_29_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram357_left.bind (run row27686Orientation.signs 8 0x31747132437173212130321021737132))).map Grid.toRows)
private def box27686_29_gram358_run0 : Option (Grid 12) := box27686_29_gram358_run0Rows.map Grid.ofRows
private theorem box27686_29_gram358_run0_eq : (box27686_29_gram357_left.bind (run row27686Orientation.signs 8 0x31747132437173212130321021737132)) = box27686_29_gram358_run0 := by decide +kernel

private theorem box27686_29_gram358_run : box27686_29_gram357_left.bind (run row27686Orientation.signs 8 0x31747132437173212130321021737132) = box27686_29_gram358_run0 :=
  box27686_29_gram358_run0_eq

def box27686_29_gram358 : Tree 12 := .close 8 0x31747132437173212130321021737132
private theorem box27686_29_gram358_checked : box27686_29_gram358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram357_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram358_run (by decide +kernel)

private def box27686_29_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram357_right.bind (run row27686Orientation.signs 17 0x213021737132703275a1321021732130321021737653632192302130632032102173))).map Grid.toRows)
private def box27686_29_gram359_run0 : Option (Grid 12) := box27686_29_gram359_run0Rows.map Grid.ofRows
private theorem box27686_29_gram359_run0_eq : (box27686_29_gram357_right.bind (run row27686Orientation.signs 17 0x213021737132703275a1321021732130321021737653632192302130632032102173)) = box27686_29_gram359_run0 := by decide +kernel

private theorem box27686_29_gram359_run : box27686_29_gram357_right.bind (run row27686Orientation.signs 17 0x213021737132703275a1321021732130321021737653632192302130632032102173) = box27686_29_gram359_run0 :=
  box27686_29_gram359_run0_eq

private def box27686_29_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram359_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram359_left : Option (Grid 12) := box27686_29_gram359_leftRows.map Grid.ofRows
private theorem box27686_29_gram359_left_eq : splitChild? row27686Orientation.signs box27686_29_gram359_run0 0 0 1 10 (108078129635756) false = box27686_29_gram359_left := by decide +kernel

private def box27686_29_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram359_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram359_right : Option (Grid 12) := box27686_29_gram359_rightRows.map Grid.ofRows
private theorem box27686_29_gram359_right_eq : splitChild? row27686Orientation.signs box27686_29_gram359_run0 0 0 1 10 (108078129635756) true = box27686_29_gram359_right := by decide +kernel

private def box27686_29_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram359_left.bind (run row27686Orientation.signs 32 0x8493632161a57632a621632161a5635261524031a621a273527398539543615275a18571a371537143713210957452732173713287a175a154a15371973121303210))).map Grid.toRows)
private def box27686_29_gram360_run0 : Option (Grid 12) := box27686_29_gram360_run0Rows.map Grid.ofRows
private theorem box27686_29_gram360_run0_eq : (box27686_29_gram359_left.bind (run row27686Orientation.signs 32 0x8493632161a57632a621632161a5635261524031a621a273527398539543615275a18571a371537143713210957452732173713287a175a154a15371973121303210)) = box27686_29_gram360_run0 := by decide +kernel

private def box27686_29_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram360_run0.bind (run row27686Orientation.signs 1 0x8493))).map Grid.toRows)
private def box27686_29_gram360_run32 : Option (Grid 12) := box27686_29_gram360_run32Rows.map Grid.ofRows
private theorem box27686_29_gram360_run32_eq : (box27686_29_gram360_run0.bind (run row27686Orientation.signs 1 0x8493)) = box27686_29_gram360_run32 := by decide +kernel

private theorem box27686_29_gram360_run : box27686_29_gram359_left.bind (run row27686Orientation.signs 33 0x8493632161a57632a621632161a5635261524031a621a273527398539543615275a18571a371537143713210957452732173713287a175a154a15371973121303210) = box27686_29_gram360_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x8493632161a57632a621632161a5635261524031a621a273527398539543615275a18571a371537143713210957452732173713287a175a154a15371973121303210 box27686_29_gram360_run0_eq (box27686_29_gram360_run32_eq)

private def box27686_29_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram360_run32 0 0 1 7 (-66787308997667) false).map Grid.toRows)
private def box27686_29_gram360_left : Option (Grid 12) := box27686_29_gram360_leftRows.map Grid.ofRows
private theorem box27686_29_gram360_left_eq : splitChild? row27686Orientation.signs box27686_29_gram360_run32 0 0 1 7 (-66787308997667) false = box27686_29_gram360_left := by decide +kernel

private def box27686_29_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram360_run32 0 0 1 7 (-66787308997667) true).map Grid.toRows)
private def box27686_29_gram360_right : Option (Grid 12) := box27686_29_gram360_rightRows.map Grid.ofRows
private theorem box27686_29_gram360_right_eq : splitChild? row27686Orientation.signs box27686_29_gram360_run32 0 0 1 7 (-66787308997667) true = box27686_29_gram360_right := by decide +kernel

private def box27686_29_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram360_left.bind (run row27686Orientation.signs 32 0x8621619086b996b898b696a390a3a98398738173a65360726352615253719741a6218621a9409840914087a382a380a38493a983a27382735273a073985395439143904375a1a47184715471a3715371437170317621))).map Grid.toRows)
private def box27686_29_gram361_run0 : Option (Grid 12) := box27686_29_gram361_run0Rows.map Grid.ofRows
private theorem box27686_29_gram361_run0_eq : (box27686_29_gram360_left.bind (run row27686Orientation.signs 32 0x8621619086b996b898b696a390a3a98398738173a65360726352615253719741a6218621a9409840914087a382a380a38493a983a27382735273a073985395439143904375a1a47184715471a3715371437170317621)) = box27686_29_gram361_run0 := by decide +kernel

private def box27686_29_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram361_run0.bind (run row27686Orientation.signs 11 0x8621619086b996b898b696a390a3a98398738173a653))).map Grid.toRows)
private def box27686_29_gram361_run32 : Option (Grid 12) := box27686_29_gram361_run32Rows.map Grid.ofRows
private theorem box27686_29_gram361_run32_eq : (box27686_29_gram361_run0.bind (run row27686Orientation.signs 11 0x8621619086b996b898b696a390a3a98398738173a653)) = box27686_29_gram361_run32 := by decide +kernel

private theorem box27686_29_gram361_run : box27686_29_gram360_left.bind (run row27686Orientation.signs 43 0x8621619086b996b898b696a390a3a98398738173a65360726352615253719741a6218621a9409840914087a382a380a38493a983a27382735273a073985395439143904375a1a47184715471a3715371437170317621) = box27686_29_gram361_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x8621619086b996b898b696a390a3a98398738173a65360726352615253719741a6218621a9409840914087a382a380a38493a983a27382735273a073985395439143904375a1a47184715471a3715371437170317621 box27686_29_gram361_run0_eq (box27686_29_gram361_run32_eq)

def box27686_29_gram361 : Tree 12 := .close 43 0x8621619086b996b898b696a390a3a98398738173a65360726352615253719741a6218621a9409840914087a382a380a38493a983a27382735273a073985395439143904375a1a47184715471a3715371437170317621
private theorem box27686_29_gram361_checked : box27686_29_gram361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram360_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram361_run (by decide +kernel)

private def box27686_29_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram360_right.bind (run row27686Orientation.signs 32 0x98b686a598a396a385a3a98398739853a65395436352a371537143713271973173216321a94091402130321087a3a983857352732173a0739853954391437132703287a175a1a4715471a3715371437132717321))).map Grid.toRows)
private def box27686_29_gram362_run0 : Option (Grid 12) := box27686_29_gram362_run0Rows.map Grid.ofRows
private theorem box27686_29_gram362_run0_eq : (box27686_29_gram360_right.bind (run row27686Orientation.signs 32 0x98b686a598a396a385a3a98398739853a65395436352a371537143713271973173216321a94091402130321087a3a983857352732173a0739853954391437132703287a175a1a4715471a3715371437132717321)) = box27686_29_gram362_run0 := by decide +kernel

private def box27686_29_gram362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram362_run0.bind (run row27686Orientation.signs 10 0x98b686a598a396a385a3a98398739853a6539543))).map Grid.toRows)
private def box27686_29_gram362_run32 : Option (Grid 12) := box27686_29_gram362_run32Rows.map Grid.ofRows
private theorem box27686_29_gram362_run32_eq : (box27686_29_gram362_run0.bind (run row27686Orientation.signs 10 0x98b686a598a396a385a3a98398739853a6539543)) = box27686_29_gram362_run32 := by decide +kernel

private theorem box27686_29_gram362_run : box27686_29_gram360_right.bind (run row27686Orientation.signs 42 0x98b686a598a396a385a3a98398739853a65395436352a371537143713271973173216321a94091402130321087a3a983857352732173a0739853954391437132703287a175a1a4715471a3715371437132717321) = box27686_29_gram362_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x98b686a598a396a385a3a98398739853a65395436352a371537143713271973173216321a94091402130321087a3a983857352732173a0739853954391437132703287a175a1a4715471a3715371437132717321 box27686_29_gram362_run0_eq (box27686_29_gram362_run32_eq)

def box27686_29_gram362 : Tree 12 := .close 42 0x98b686a598a396a385a3a98398739853a65395436352a371537143713271973173216321a94091402130321087a3a983857352732173a0739853954391437132703287a175a1a4715471a3715371437132717321
private theorem box27686_29_gram362_checked : box27686_29_gram362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram360_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram362_run (by decide +kernel)

def box27686_29_gram360 : Tree 12 := .split 33 0x8493632161a57632a621632161a5635261524031a621a273527398539543615275a18571a371537143713210957452732173713287a175a154a15371973121303210 1 7 (-66787308997667) box27686_29_gram361 box27686_29_gram362
private theorem box27686_29_gram360_checked : box27686_29_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram359_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram360_run box27686_29_gram360_left_eq box27686_29_gram360_right_eq box27686_29_gram361_checked box27686_29_gram362_checked

private def box27686_29_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram359_right.bind (run row27686Orientation.signs 8 0x63524031a2735273a07375a153714371))).map Grid.toRows)
private def box27686_29_gram363_run0 : Option (Grid 12) := box27686_29_gram363_run0Rows.map Grid.ofRows
private theorem box27686_29_gram363_run0_eq : (box27686_29_gram359_right.bind (run row27686Orientation.signs 8 0x63524031a2735273a07375a153714371)) = box27686_29_gram363_run0 := by decide +kernel

private theorem box27686_29_gram363_run : box27686_29_gram359_right.bind (run row27686Orientation.signs 8 0x63524031a2735273a07375a153714371) = box27686_29_gram363_run0 :=
  box27686_29_gram363_run0_eq

private def box27686_29_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram363_run0 0 0 1 7 (-66787308997667) false).map Grid.toRows)
private def box27686_29_gram363_left : Option (Grid 12) := box27686_29_gram363_leftRows.map Grid.ofRows
private theorem box27686_29_gram363_left_eq : splitChild? row27686Orientation.signs box27686_29_gram363_run0 0 0 1 7 (-66787308997667) false = box27686_29_gram363_left := by decide +kernel

private def box27686_29_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram363_run0 0 0 1 7 (-66787308997667) true).map Grid.toRows)
private def box27686_29_gram363_right : Option (Grid 12) := box27686_29_gram363_rightRows.map Grid.ofRows
private theorem box27686_29_gram363_right_eq : splitChild? row27686Orientation.signs box27686_29_gram363_run0 0 0 1 7 (-66787308997667) true = box27686_29_gram363_right := by decide +kernel

private def box27686_29_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram363_left.bind (run row27686Orientation.signs 32 0x6372762161a57632a6216321635261529741a94091409610a9749574849352739853954390436072615276328571547153719741a0414031957487a375a3a2735273914375a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_29_gram364_run0 : Option (Grid 12) := box27686_29_gram364_run0Rows.map Grid.ofRows
private theorem box27686_29_gram364_run0_eq : (box27686_29_gram363_left.bind (run row27686Orientation.signs 32 0x6372762161a57632a6216321635261529741a94091409610a9749574849352739853954390436072615276328571547153719741a0414031957487a375a3a2735273914375a1a4715471a371537143717031)) = box27686_29_gram364_run0 := by decide +kernel

private def box27686_29_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram364_run0.bind (run row27686Orientation.signs 9 0x6372762161a57632a6216321635261529741))).map Grid.toRows)
private def box27686_29_gram364_run32 : Option (Grid 12) := box27686_29_gram364_run32Rows.map Grid.ofRows
private theorem box27686_29_gram364_run32_eq : (box27686_29_gram364_run0.bind (run row27686Orientation.signs 9 0x6372762161a57632a6216321635261529741)) = box27686_29_gram364_run32 := by decide +kernel

private theorem box27686_29_gram364_run : box27686_29_gram363_left.bind (run row27686Orientation.signs 41 0x6372762161a57632a6216321635261529741a94091409610a9749574849352739853954390436072615276328571547153719741a0414031957487a375a3a2735273914375a1a4715471a371537143717031) = box27686_29_gram364_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x6372762161a57632a6216321635261529741a94091409610a9749574849352739853954390436072615276328571547153719741a0414031957487a375a3a2735273914375a1a4715471a371537143717031 box27686_29_gram364_run0_eq (box27686_29_gram364_run32_eq)

private def box27686_29_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram364_run32 0 0 3 7 (-31478765812536) false).map Grid.toRows)
private def box27686_29_gram364_left : Option (Grid 12) := box27686_29_gram364_leftRows.map Grid.ofRows
private theorem box27686_29_gram364_left_eq : splitChild? row27686Orientation.signs box27686_29_gram364_run32 0 0 3 7 (-31478765812536) false = box27686_29_gram364_left := by decide +kernel

private def box27686_29_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram364_run32 0 0 3 7 (-31478765812536) true).map Grid.toRows)
private def box27686_29_gram364_right : Option (Grid 12) := box27686_29_gram364_rightRows.map Grid.ofRows
private theorem box27686_29_gram364_right_eq : splitChild? row27686Orientation.signs box27686_29_gram364_run32 0 0 3 7 (-31478765812536) true = box27686_29_gram364_right := by decide +kernel

private def box27686_29_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram364_left.bind (run row27686Orientation.signs 21 0x9265957492a3a95397539653956296526352529692a3a9739673a273527397439543a371537143719731))).map Grid.toRows)
private def box27686_29_gram365_run0 : Option (Grid 12) := box27686_29_gram365_run0Rows.map Grid.ofRows
private theorem box27686_29_gram365_run0_eq : (box27686_29_gram364_left.bind (run row27686Orientation.signs 21 0x9265957492a3a95397539653956296526352529692a3a9739673a273527397439543a371537143719731)) = box27686_29_gram365_run0 := by decide +kernel

private theorem box27686_29_gram365_run : box27686_29_gram364_left.bind (run row27686Orientation.signs 21 0x9265957492a3a95397539653956296526352529692a3a9739673a273527397439543a371537143719731) = box27686_29_gram365_run0 :=
  box27686_29_gram365_run0_eq

def box27686_29_gram365 : Tree 12 := .close 21 0x9265957492a3a95397539653956296526352529692a3a9739673a273527397439543a371537143719731
private theorem box27686_29_gram365_checked : box27686_29_gram365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram364_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram365_run (by decide +kernel)

private def box27686_29_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram364_right.bind (run row27686Orientation.signs 32 0x956096b898b690a3a9839873867350739543607296526352763253717621632198402130321086b987a375a392a380a3a9839673a27352732173a0738073a37197317031))).map Grid.toRows)
private def box27686_29_gram366_run0 : Option (Grid 12) := box27686_29_gram366_run0Rows.map Grid.ofRows
private theorem box27686_29_gram366_run0_eq : (box27686_29_gram364_right.bind (run row27686Orientation.signs 32 0x956096b898b690a3a9839873867350739543607296526352763253717621632198402130321086b987a375a392a380a3a9839673a27352732173a0738073a37197317031)) = box27686_29_gram366_run0 := by decide +kernel

private def box27686_29_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram366_run0.bind (run row27686Orientation.signs 2 0x956096b8))).map Grid.toRows)
private def box27686_29_gram366_run32 : Option (Grid 12) := box27686_29_gram366_run32Rows.map Grid.ofRows
private theorem box27686_29_gram366_run32_eq : (box27686_29_gram366_run0.bind (run row27686Orientation.signs 2 0x956096b8)) = box27686_29_gram366_run32 := by decide +kernel

private theorem box27686_29_gram366_run : box27686_29_gram364_right.bind (run row27686Orientation.signs 34 0x956096b898b690a3a9839873867350739543607296526352763253717621632198402130321086b987a375a392a380a3a9839673a27352732173a0738073a37197317031) = box27686_29_gram366_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x956096b898b690a3a9839873867350739543607296526352763253717621632198402130321086b987a375a392a380a3a9839673a27352732173a0738073a37197317031 box27686_29_gram366_run0_eq (box27686_29_gram366_run32_eq)

def box27686_29_gram366 : Tree 12 := .close 34 0x956096b898b690a3a9839873867350739543607296526352763253717621632198402130321086b987a375a392a380a3a9839673a27352732173a0738073a37197317031
private theorem box27686_29_gram366_checked : box27686_29_gram366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram364_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram366_run (by decide +kernel)

def box27686_29_gram364 : Tree 12 := .split 41 0x6372762161a57632a6216321635261529741a94091409610a9749574849352739853954390436072615276328571547153719741a0414031957487a375a3a2735273914375a1a4715471a371537143717031 3 7 (-31478765812536) box27686_29_gram365 box27686_29_gram366
private theorem box27686_29_gram364_checked : box27686_29_gram364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram363_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram364_run box27686_29_gram364_left_eq box27686_29_gram364_right_eq box27686_29_gram365_checked box27686_29_gram366_checked

private def box27686_29_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram363_right.bind (run row27686Orientation.signs 32 0x529696a392a3a2735273a65395436372635275a15471a37153714371327176217321a9402130321061a5a974957475a352732173a073a653904376327132703275a1a4715471a371537143713271a071407170317321a021))).map Grid.toRows)
private def box27686_29_gram367_run0 : Option (Grid 12) := box27686_29_gram367_run0Rows.map Grid.ofRows
private theorem box27686_29_gram367_run0_eq : (box27686_29_gram363_right.bind (run row27686Orientation.signs 32 0x529696a392a3a2735273a65395436372635275a15471a37153714371327176217321a9402130321061a5a974957475a352732173a073a653904376327132703275a1a4715471a371537143713271a071407170317321a021)) = box27686_29_gram367_run0 := by decide +kernel

private def box27686_29_gram367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram367_run0.bind (run row27686Orientation.signs 12 0x529696a392a3a2735273a65395436372635275a15471a371))).map Grid.toRows)
private def box27686_29_gram367_run32 : Option (Grid 12) := box27686_29_gram367_run32Rows.map Grid.ofRows
private theorem box27686_29_gram367_run32_eq : (box27686_29_gram367_run0.bind (run row27686Orientation.signs 12 0x529696a392a3a2735273a65395436372635275a15471a371)) = box27686_29_gram367_run32 := by decide +kernel

private theorem box27686_29_gram367_run : box27686_29_gram363_right.bind (run row27686Orientation.signs 44 0x529696a392a3a2735273a65395436372635275a15471a37153714371327176217321a9402130321061a5a974957475a352732173a073a653904376327132703275a1a4715471a371537143713271a071407170317321a021) = box27686_29_gram367_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x529696a392a3a2735273a65395436372635275a15471a37153714371327176217321a9402130321061a5a974957475a352732173a073a653904376327132703275a1a4715471a371537143713271a071407170317321a021 box27686_29_gram367_run0_eq (box27686_29_gram367_run32_eq)

def box27686_29_gram367 : Tree 12 := .close 44 0x529696a392a3a2735273a65395436372635275a15471a37153714371327176217321a9402130321061a5a974957475a352732173a073a653904376327132703275a1a4715471a371537143713271a071407170317321a021
private theorem box27686_29_gram367_checked : box27686_29_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram363_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram367_run (by decide +kernel)

def box27686_29_gram363 : Tree 12 := .split 8 0x63524031a2735273a07375a153714371 1 7 (-66787308997667) box27686_29_gram364 box27686_29_gram367
private theorem box27686_29_gram363_checked : box27686_29_gram363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram359_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram363_run box27686_29_gram363_left_eq box27686_29_gram363_right_eq box27686_29_gram364_checked box27686_29_gram367_checked

def box27686_29_gram359 : Tree 12 := .split 17 0x213021737132703275a1321021732130321021737653632192302130632032102173 1 10 (108078129635756) box27686_29_gram360 box27686_29_gram363
private theorem box27686_29_gram359_checked : box27686_29_gram359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram357_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram359_run box27686_29_gram359_left_eq box27686_29_gram359_right_eq box27686_29_gram360_checked box27686_29_gram363_checked

def box27686_29_gram357 : Tree 12 := .split 3 0x213032102173 3 7 (-37352136240708) box27686_29_gram358 box27686_29_gram359
private theorem box27686_29_gram357_checked : box27686_29_gram357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram351_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram357_run box27686_29_gram357_left_eq box27686_29_gram357_right_eq box27686_29_gram358_checked box27686_29_gram359_checked

def box27686_29_gram351 : Tree 12 := .split 33 0x4372423143724231213032102173437242312130321043a72173a471a371213032102173713221303210217321303210217321303210217321303210217321303270 1 10 (96827986068339) box27686_29_gram352 box27686_29_gram357
private theorem box27686_29_gram351_checked : box27686_29_gram351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram349_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram351_run box27686_29_gram351_left_eq box27686_29_gram351_right_eq box27686_29_gram352_checked box27686_29_gram357_checked

def box27686_29_gram349 : Tree 12 := .split 0 0x0 3 7 (-49098877097051) box27686_29_gram350 box27686_29_gram351
theorem box27686_29_gram349_checked : box27686_29_gram349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram339_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram349_run box27686_29_gram349_left_eq box27686_29_gram349_right_eq box27686_29_gram350_checked box27686_29_gram351_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
