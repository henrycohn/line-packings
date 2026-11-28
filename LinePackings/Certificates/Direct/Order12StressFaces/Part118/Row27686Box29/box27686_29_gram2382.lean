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
private def box27686_29_gram2382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2381_left.bind (run row27686Orientation.signs 16 0x61a5a62161a5a62161a5a62161a5a62161a5765363525371527387a175a154a1))).map Grid.toRows)
private def box27686_29_gram2382_run0 : Option (Grid 12) := box27686_29_gram2382_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2382_run0_eq : (box27686_29_gram2381_left.bind (run row27686Orientation.signs 16 0x61a5a62161a5a62161a5a62161a5a62161a5765363525371527387a175a154a1)) = box27686_29_gram2382_run0 := by decide +kernel

private theorem box27686_29_gram2382_run : box27686_29_gram2381_left.bind (run row27686Orientation.signs 16 0x61a5a62161a5a62161a5a62161a5a62161a5765363525371527387a175a154a1) = box27686_29_gram2382_run0 :=
  box27686_29_gram2382_run0_eq

private def box27686_29_gram2382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2382_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram2382_left : Option (Grid 12) := box27686_29_gram2382_leftRows.map Grid.ofRows
private theorem box27686_29_gram2382_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2382_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram2382_left := by decide +kernel

private def box27686_29_gram2382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2382_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram2382_right : Option (Grid 12) := box27686_29_gram2382_rightRows.map Grid.ofRows
private theorem box27686_29_gram2382_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2382_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram2382_right := by decide +kernel

private def box27686_29_gram2383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2382_left.bind (run row27686Orientation.signs 7 0x6175762143a7617575a1a4717621))).map Grid.toRows)
private def box27686_29_gram2383_run0 : Option (Grid 12) := box27686_29_gram2383_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2383_run0_eq : (box27686_29_gram2382_left.bind (run row27686Orientation.signs 7 0x6175762143a7617575a1a4717621)) = box27686_29_gram2383_run0 := by decide +kernel

private theorem box27686_29_gram2383_run : box27686_29_gram2382_left.bind (run row27686Orientation.signs 7 0x6175762143a7617575a1a4717621) = box27686_29_gram2383_run0 :=
  box27686_29_gram2383_run0_eq

private def box27686_29_gram2383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2383_run0 0 0 3 7 (39001679325525) false).map Grid.toRows)
private def box27686_29_gram2383_left : Option (Grid 12) := box27686_29_gram2383_leftRows.map Grid.ofRows
private theorem box27686_29_gram2383_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2383_run0 0 0 3 7 (39001679325525) false = box27686_29_gram2383_left := by decide +kernel

private def box27686_29_gram2383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2383_run0 0 0 3 7 (39001679325525) true).map Grid.toRows)
private def box27686_29_gram2383_right : Option (Grid 12) := box27686_29_gram2383_rightRows.map Grid.ofRows
private theorem box27686_29_gram2383_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2383_run0 0 0 3 7 (39001679325525) true = box27686_29_gram2383_right := by decide +kernel

private def box27686_29_gram2384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2383_left.bind (run row27686Orientation.signs 25 0xa27381732173321061a5217332109731a621a940a27382732173914390434031321043a7a97487a32173a073a37143717031))).map Grid.toRows)
private def box27686_29_gram2384_run0 : Option (Grid 12) := box27686_29_gram2384_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2384_run0_eq : (box27686_29_gram2383_left.bind (run row27686Orientation.signs 25 0xa27381732173321061a5217332109731a621a940a27382732173914390434031321043a7a97487a32173a073a37143717031)) = box27686_29_gram2384_run0 := by decide +kernel

private theorem box27686_29_gram2384_run : box27686_29_gram2383_left.bind (run row27686Orientation.signs 25 0xa27381732173321061a5217332109731a621a940a27382732173914390434031321043a7a97487a32173a073a37143717031) = box27686_29_gram2384_run0 :=
  box27686_29_gram2384_run0_eq

private def box27686_29_gram2384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2384_run0 0 0 1 10 (124953344986881) false).map Grid.toRows)
private def box27686_29_gram2384_left : Option (Grid 12) := box27686_29_gram2384_leftRows.map Grid.ofRows
private theorem box27686_29_gram2384_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2384_run0 0 0 1 10 (124953344986881) false = box27686_29_gram2384_left := by decide +kernel

private def box27686_29_gram2384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2384_run0 0 0 1 10 (124953344986881) true).map Grid.toRows)
private def box27686_29_gram2384_right : Option (Grid 12) := box27686_29_gram2384_rightRows.map Grid.ofRows
private theorem box27686_29_gram2384_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2384_run0 0 0 1 10 (124953344986881) true = box27686_29_gram2384_right := by decide +kernel

private def box27686_29_gram2385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2384_left.bind (run row27686Orientation.signs 26 0x826186b996b898b661a5827381739671a62186217621984084a761a587a382a380a3a2738173a073807387a182a1a471a371a621))).map Grid.toRows)
private def box27686_29_gram2385_run0 : Option (Grid 12) := box27686_29_gram2385_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2385_run0_eq : (box27686_29_gram2384_left.bind (run row27686Orientation.signs 26 0x826186b996b898b661a5827381739671a62186217621984084a761a587a382a380a3a2738173a073807387a182a1a471a371a621)) = box27686_29_gram2385_run0 := by decide +kernel

private theorem box27686_29_gram2385_run : box27686_29_gram2384_left.bind (run row27686Orientation.signs 26 0x826186b996b898b661a5827381739671a62186217621984084a761a587a382a380a3a2738173a073807387a182a1a471a371a621) = box27686_29_gram2385_run0 :=
  box27686_29_gram2385_run0_eq

def box27686_29_gram2385 : Tree 12 := .close 26 0x826186b996b898b661a5827381739671a62186217621984084a761a587a382a380a3a2738173a073807387a182a1a471a371a621
private theorem box27686_29_gram2385_checked : box27686_29_gram2385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2384_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2385_run (by decide +kernel)

private def box27686_29_gram2386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2384_right.bind (run row27686Orientation.signs 32 0x96b898b696719731862176219840914086b996b884a798b661a582a390a3a273817321738073914387a182a1967197314031a62186217621a94098409140321084a743a761a587a382a390a3a27381732173a073807387a182a1a471a371a6213210))).map Grid.toRows)
private def box27686_29_gram2386_run0 : Option (Grid 12) := box27686_29_gram2386_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2386_run0_eq : (box27686_29_gram2384_right.bind (run row27686Orientation.signs 32 0x96b898b696719731862176219840914086b996b884a798b661a582a390a3a273817321738073914387a182a1967197314031a62186217621a94098409140321084a743a761a587a382a390a3a27381732173a073807387a182a1a471a371a6213210)) = box27686_29_gram2386_run0 := by decide +kernel

private def box27686_29_gram2386_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2386_run0.bind (run row27686Orientation.signs 17 0x96b898b696719731862176219840914086b996b884a798b661a582a390a3a2738173))).map Grid.toRows)
private def box27686_29_gram2386_run32 : Option (Grid 12) := box27686_29_gram2386_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2386_run32_eq : (box27686_29_gram2386_run0.bind (run row27686Orientation.signs 17 0x96b898b696719731862176219840914086b996b884a798b661a582a390a3a2738173)) = box27686_29_gram2386_run32 := by decide +kernel

private theorem box27686_29_gram2386_run : box27686_29_gram2384_right.bind (run row27686Orientation.signs 49 0x96b898b696719731862176219840914086b996b884a798b661a582a390a3a273817321738073914387a182a1967197314031a62186217621a94098409140321084a743a761a587a382a390a3a27381732173a073807387a182a1a471a371a6213210) = box27686_29_gram2386_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x96b898b696719731862176219840914086b996b884a798b661a582a390a3a273817321738073914387a182a1967197314031a62186217621a94098409140321084a743a761a587a382a390a3a27381732173a073807387a182a1a471a371a6213210 box27686_29_gram2386_run0_eq (box27686_29_gram2386_run32_eq)

def box27686_29_gram2386 : Tree 12 := .close 49 0x96b898b696719731862176219840914086b996b884a798b661a582a390a3a273817321738073914387a182a1967197314031a62186217621a94098409140321084a743a761a587a382a390a3a27381732173a073807387a182a1a471a371a6213210
private theorem box27686_29_gram2386_checked : box27686_29_gram2386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2384_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2386_run (by decide +kernel)

def box27686_29_gram2384 : Tree 12 := .split 25 0xa27381732173321061a5217332109731a621a940a27382732173914390434031321043a7a97487a32173a073a37143717031 1 10 (124953344986881) box27686_29_gram2385 box27686_29_gram2386
private theorem box27686_29_gram2384_checked : box27686_29_gram2384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2383_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2384_run box27686_29_gram2384_left_eq box27686_29_gram2384_right_eq box27686_29_gram2385_checked box27686_29_gram2386_checked

private def box27686_29_gram2387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2383_right.bind (run row27686Orientation.signs 32 0x769196719761763163b996b8b39898b66175763286b963b996b8b39898b69671862186b996b898b661a5827321739671a62186217621321086b996b898b661a5a2738273217382a19671a62186217621321096b898b661a5a27382738173217382a19671a621862176219840321096b884a798b661a5a2738273217387a182a19671a621862176219840321096b884a798b661a5a273827381732173807387a182a19671a621862176219840321084a761a5a273827381732173807387a182a19731a621914032106175a273817321739143904340317621321043a787a32173a37143717031))).map Grid.toRows)
private def box27686_29_gram2387_run0 : Option (Grid 12) := box27686_29_gram2387_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2387_run0_eq : (box27686_29_gram2383_right.bind (run row27686Orientation.signs 32 0x769196719761763163b996b8b39898b66175763286b963b996b8b39898b69671862186b996b898b661a5827321739671a62186217621321086b996b898b661a5a2738273217382a19671a62186217621321096b898b661a5a27382738173217382a19671a621862176219840321096b884a798b661a5a2738273217387a182a19671a621862176219840321096b884a798b661a5a273827381732173807387a182a19671a621862176219840321084a761a5a273827381732173807387a182a19731a621914032106175a273817321739143904340317621321043a787a32173a37143717031)) = box27686_29_gram2387_run0 := by decide +kernel

private def box27686_29_gram2387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2387_run0.bind (run row27686Orientation.signs 32 0x769196719761763163b996b8b39898b66175763286b963b996b8b39898b69671862186b996b898b661a5827321739671a62186217621321086b996b898b661a5a2738273217382a19671a62186217621321096b898b661a5a27382738173217382a19671a621862176219840321096b884a798b661a5a2738273217387a182a19671a621862176219840321096b884a798b661a5a273827381732173807387a182a19671a621))).map Grid.toRows)
private def box27686_29_gram2387_run32 : Option (Grid 12) := box27686_29_gram2387_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2387_run32_eq : (box27686_29_gram2387_run0.bind (run row27686Orientation.signs 32 0x769196719761763163b996b8b39898b66175763286b963b996b8b39898b69671862186b996b898b661a5827321739671a62186217621321086b996b898b661a5a2738273217382a19671a62186217621321096b898b661a5a27382738173217382a19671a621862176219840321096b884a798b661a5a2738273217387a182a19671a621862176219840321096b884a798b661a5a273827381732173807387a182a19671a621)) = box27686_29_gram2387_run32 := by decide +kernel

private def box27686_29_gram2387_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2387_run32.bind (run row27686Orientation.signs 32 0x769196719761763163b996b8b39898b66175763286b963b996b8b39898b69671862186b996b898b661a5827321739671a62186217621321086b996b898b661a5a2738273217382a19671a62186217621321096b898b661a5a27382738173217382a19671a621))).map Grid.toRows)
private def box27686_29_gram2387_run64 : Option (Grid 12) := box27686_29_gram2387_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2387_run64_eq : (box27686_29_gram2387_run32.bind (run row27686Orientation.signs 32 0x769196719761763163b996b8b39898b66175763286b963b996b8b39898b69671862186b996b898b661a5827321739671a62186217621321086b996b898b661a5a2738273217382a19671a62186217621321096b898b661a5a27382738173217382a19671a621)) = box27686_29_gram2387_run64 := by decide +kernel

private def box27686_29_gram2387_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2387_run64.bind (run row27686Orientation.signs 19 0x769196719761763163b996b8b39898b66175763286b963b996b8b39898b69671862186b996b8))).map Grid.toRows)
private def box27686_29_gram2387_run96 : Option (Grid 12) := box27686_29_gram2387_run96Rows.map Grid.ofRows
private theorem box27686_29_gram2387_run96_eq : (box27686_29_gram2387_run64.bind (run row27686Orientation.signs 19 0x769196719761763163b996b8b39898b66175763286b963b996b8b39898b69671862186b996b8)) = box27686_29_gram2387_run96 := by decide +kernel

private theorem box27686_29_gram2387_run : box27686_29_gram2383_right.bind (run row27686Orientation.signs 115 0x769196719761763163b996b8b39898b66175763286b963b996b8b39898b69671862186b996b898b661a5827321739671a62186217621321086b996b898b661a5a2738273217382a19671a62186217621321096b898b661a5a27382738173217382a19671a621862176219840321096b884a798b661a5a2738273217387a182a19671a621862176219840321096b884a798b661a5a273827381732173807387a182a19671a621862176219840321084a761a5a273827381732173807387a182a19731a621914032106175a273817321739143904340317621321043a787a32173a37143717031) = box27686_29_gram2387_run96 :=
  run_from_eq row27686Orientation.signs 32 83 0x769196719761763163b996b8b39898b66175763286b963b996b8b39898b69671862186b996b898b661a5827321739671a62186217621321086b996b898b661a5a2738273217382a19671a62186217621321096b898b661a5a27382738173217382a19671a621862176219840321096b884a798b661a5a2738273217387a182a19671a621862176219840321096b884a798b661a5a273827381732173807387a182a19671a621862176219840321084a761a5a273827381732173807387a182a19731a621914032106175a273817321739143904340317621321043a787a32173a37143717031 box27686_29_gram2387_run0_eq (run_from_eq row27686Orientation.signs 32 51 0x769196719761763163b996b8b39898b66175763286b963b996b8b39898b69671862186b996b898b661a5827321739671a62186217621321086b996b898b661a5a2738273217382a19671a62186217621321096b898b661a5a27382738173217382a19671a621862176219840321096b884a798b661a5a2738273217387a182a19671a621862176219840321096b884a798b661a5a273827381732173807387a182a19671a621 box27686_29_gram2387_run32_eq (run_from_eq row27686Orientation.signs 32 19 0x769196719761763163b996b8b39898b66175763286b963b996b8b39898b69671862186b996b898b661a5827321739671a62186217621321086b996b898b661a5a2738273217382a19671a62186217621321096b898b661a5a27382738173217382a19671a621 box27686_29_gram2387_run64_eq (box27686_29_gram2387_run96_eq)))

def box27686_29_gram2387 : Tree 12 := .close 115 0x769196719761763163b996b8b39898b66175763286b963b996b8b39898b69671862186b996b898b661a5827321739671a62186217621321086b996b898b661a5a2738273217382a19671a62186217621321096b898b661a5a27382738173217382a19671a621862176219840321096b884a798b661a5a2738273217387a182a19671a621862176219840321096b884a798b661a5a273827381732173807387a182a19671a621862176219840321084a761a5a273827381732173807387a182a19731a621914032106175a273817321739143904340317621321043a787a32173a37143717031
private theorem box27686_29_gram2387_checked : box27686_29_gram2387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2383_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2387_run (by decide +kernel)

def box27686_29_gram2383 : Tree 12 := .split 7 0x6175762143a7617575a1a4717621 3 7 (39001679325525) box27686_29_gram2384 box27686_29_gram2387
private theorem box27686_29_gram2383_checked : box27686_29_gram2383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2382_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2383_run box27686_29_gram2383_left_eq box27686_29_gram2383_right_eq box27686_29_gram2384_checked box27686_29_gram2387_checked

private def box27686_29_gram2388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2382_right.bind (run row27686Orientation.signs 5 0x5031a471547153714371))).map Grid.toRows)
private def box27686_29_gram2388_run0 : Option (Grid 12) := box27686_29_gram2388_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2388_run0_eq : (box27686_29_gram2382_right.bind (run row27686Orientation.signs 5 0x5031a471547153714371)) = box27686_29_gram2388_run0 := by decide +kernel

private theorem box27686_29_gram2388_run : box27686_29_gram2382_right.bind (run row27686Orientation.signs 5 0x5031a471547153714371) = box27686_29_gram2388_run0 :=
  box27686_29_gram2388_run0_eq

private def box27686_29_gram2388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2388_run0 0 0 3 7 (39001679325525) false).map Grid.toRows)
private def box27686_29_gram2388_left : Option (Grid 12) := box27686_29_gram2388_leftRows.map Grid.ofRows
private theorem box27686_29_gram2388_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2388_run0 0 0 3 7 (39001679325525) false = box27686_29_gram2388_left := by decide +kernel

private def box27686_29_gram2388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2388_run0 0 0 3 7 (39001679325525) true).map Grid.toRows)
private def box27686_29_gram2388_right : Option (Grid 12) := box27686_29_gram2388_rightRows.map Grid.ofRows
private theorem box27686_29_gram2388_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2388_run0 0 0 3 7 (39001679325525) true = box27686_29_gram2388_right := by decide +kernel

private def box27686_29_gram2389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2388_left.bind (run row27686Orientation.signs 32 0x60212130321061a5b794a273827381732173703287a1647197314231a62176219140213032106175a27321739143403176212130321043a787a32173a3717031))).map Grid.toRows)
private def box27686_29_gram2389_run0 : Option (Grid 12) := box27686_29_gram2389_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2389_run0_eq : (box27686_29_gram2388_left.bind (run row27686Orientation.signs 32 0x60212130321061a5b794a273827381732173703287a1647197314231a62176219140213032106175a27321739143403176212130321043a787a32173a3717031)) = box27686_29_gram2389_run0 := by decide +kernel

private theorem box27686_29_gram2389_run : box27686_29_gram2388_left.bind (run row27686Orientation.signs 32 0x60212130321061a5b794a273827381732173703287a1647197314231a62176219140213032106175a27321739143403176212130321043a787a32173a3717031) = box27686_29_gram2389_run0 :=
  box27686_29_gram2389_run0_eq

private def box27686_29_gram2389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2389_run0 0 0 1 10 (124953344986881) false).map Grid.toRows)
private def box27686_29_gram2389_left : Option (Grid 12) := box27686_29_gram2389_leftRows.map Grid.ofRows
private theorem box27686_29_gram2389_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2389_run0 0 0 1 10 (124953344986881) false = box27686_29_gram2389_left := by decide +kernel

private def box27686_29_gram2389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2389_run0 0 0 1 10 (124953344986881) true).map Grid.toRows)
private def box27686_29_gram2389_right : Option (Grid 12) := box27686_29_gram2389_rightRows.map Grid.ofRows
private theorem box27686_29_gram2389_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2389_run0 0 0 1 10 (124953344986881) true = box27686_29_gram2389_right := by decide +kernel

private def box27686_29_gram2390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2389_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b193b38186219840964086b996b898b6b17664a561a5b785b175b165b783857381738073607287a185a184a164715371a6218621762160219840964096b898b6b58664a561a58173807384a26072857164718541a6218621762160219840964084a764a561a587a382a380a3a2738173a073807387a175a154a182a1a471a371a621))).map Grid.toRows)
private def box27686_29_gram2390_run0 : Option (Grid 12) := box27686_29_gram2390_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2390_run0_eq : (box27686_29_gram2389_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b193b38186219840964086b996b898b6b17664a561a5b785b175b165b783857381738073607287a185a184a164715371a6218621762160219840964096b898b6b58664a561a58173807384a26072857164718541a6218621762160219840964084a764a561a587a382a380a3a2738173a073807387a175a154a182a1a471a371a621)) = box27686_29_gram2390_run0 := by decide +kernel

private def box27686_29_gram2390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2390_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b6b193b38186219840964086b996b898b6b17664a561a5b785b175b165b783857381738073607287a185a184a164715371a6218621762160219840964096b898b6b586))).map Grid.toRows)
private def box27686_29_gram2390_run32 : Option (Grid 12) := box27686_29_gram2390_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2390_run32_eq : (box27686_29_gram2390_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b6b193b38186219840964086b996b898b6b17664a561a5b785b175b165b783857381738073607287a185a184a164715371a6218621762160219840964096b898b6b586)) = box27686_29_gram2390_run32 := by decide +kernel

private def box27686_29_gram2390_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2390_run32.bind (run row27686Orientation.signs 4 0x61b8b19898b6b193))).map Grid.toRows)
private def box27686_29_gram2390_run64 : Option (Grid 12) := box27686_29_gram2390_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2390_run64_eq : (box27686_29_gram2390_run32.bind (run row27686Orientation.signs 4 0x61b8b19898b6b193)) = box27686_29_gram2390_run64 := by decide +kernel

private theorem box27686_29_gram2390_run : box27686_29_gram2389_left.bind (run row27686Orientation.signs 68 0x61b8b19898b6b193b38186219840964086b996b898b6b17664a561a5b785b175b165b783857381738073607287a185a184a164715371a6218621762160219840964096b898b6b58664a561a58173807384a26072857164718541a6218621762160219840964084a764a561a587a382a380a3a2738173a073807387a175a154a182a1a471a371a621) = box27686_29_gram2390_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x61b8b19898b6b193b38186219840964086b996b898b6b17664a561a5b785b175b165b783857381738073607287a185a184a164715371a6218621762160219840964096b898b6b58664a561a58173807384a26072857164718541a6218621762160219840964084a764a561a587a382a380a3a2738173a073807387a175a154a182a1a471a371a621 box27686_29_gram2390_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x61b8b19898b6b193b38186219840964086b996b898b6b17664a561a5b785b175b165b783857381738073607287a185a184a164715371a6218621762160219840964096b898b6b586 box27686_29_gram2390_run32_eq (box27686_29_gram2390_run64_eq))

def box27686_29_gram2390 : Tree 12 := .close 68 0x61b8b19898b6b193b38186219840964086b996b898b6b17664a561a5b785b175b165b783857381738073607287a185a184a164715371a6218621762160219840964096b898b6b58664a561a58173807384a26072857164718541a6218621762160219840964084a764a561a587a382a380a3a2738173a073807387a175a154a182a1a471a371a621
private theorem box27686_29_gram2390_checked : box27686_29_gram2390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2389_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2390_run (by decide +kernel)

private def box27686_29_gram2391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2389_right.bind (run row27686Orientation.signs 15 0x61a587a1a62143a761a59574a273817387a175a184a154a182a1a371a621))).map Grid.toRows)
private def box27686_29_gram2391_run0 : Option (Grid 12) := box27686_29_gram2391_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2391_run0_eq : (box27686_29_gram2389_right.bind (run row27686Orientation.signs 15 0x61a587a1a62143a761a59574a273817387a175a184a154a182a1a371a621)) = box27686_29_gram2391_run0 := by decide +kernel

private theorem box27686_29_gram2391_run : box27686_29_gram2389_right.bind (run row27686Orientation.signs 15 0x61a587a1a62143a761a59574a273817387a175a184a154a182a1a371a621) = box27686_29_gram2391_run0 :=
  box27686_29_gram2391_run0_eq

private def box27686_29_gram2391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2391_run0 0 0 1 7 (-34842497851675) false).map Grid.toRows)
private def box27686_29_gram2391_left : Option (Grid 12) := box27686_29_gram2391_leftRows.map Grid.ofRows
private theorem box27686_29_gram2391_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2391_run0 0 0 1 7 (-34842497851675) false = box27686_29_gram2391_left := by decide +kernel

private def box27686_29_gram2391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2391_run0 0 0 1 7 (-34842497851675) true).map Grid.toRows)
private def box27686_29_gram2391_right : Option (Grid 12) := box27686_29_gram2391_rightRows.map Grid.ofRows
private theorem box27686_29_gram2391_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2391_run0 0 0 1 7 (-34842497851675) true = box27686_29_gram2391_right := by decide +kernel

private def box27686_29_gram2392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2391_left.bind (run row27686Orientation.signs 32 0x81b991b898b6b1766175b193817387a1b78196717621984084a781a76175b38487a380a3b1932173a073807391439043b162843275a1a471a3714371703186217621))).map Grid.toRows)
private def box27686_29_gram2392_run0 : Option (Grid 12) := box27686_29_gram2392_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2392_run0_eq : (box27686_29_gram2391_left.bind (run row27686Orientation.signs 32 0x81b991b898b6b1766175b193817387a1b78196717621984084a781a76175b38487a380a3b1932173a073807391439043b162843275a1a471a3714371703186217621)) = box27686_29_gram2392_run0 := by decide +kernel

private def box27686_29_gram2392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2392_run0.bind (run row27686Orientation.signs 1 0x81b9))).map Grid.toRows)
private def box27686_29_gram2392_run32 : Option (Grid 12) := box27686_29_gram2392_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2392_run32_eq : (box27686_29_gram2392_run0.bind (run row27686Orientation.signs 1 0x81b9)) = box27686_29_gram2392_run32 := by decide +kernel

private theorem box27686_29_gram2392_run : box27686_29_gram2391_left.bind (run row27686Orientation.signs 33 0x81b991b898b6b1766175b193817387a1b78196717621984084a781a76175b38487a380a3b1932173a073807391439043b162843275a1a471a3714371703186217621) = box27686_29_gram2392_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x81b991b898b6b1766175b193817387a1b78196717621984084a781a76175b38487a380a3b1932173a073807391439043b162843275a1a471a3714371703186217621 box27686_29_gram2392_run0_eq (box27686_29_gram2392_run32_eq)

def box27686_29_gram2392 : Tree 12 := .close 33 0x81b991b898b6b1766175b193817387a1b78196717621984084a781a76175b38487a380a3b1932173a073807391439043b162843275a1a471a3714371703186217621
private theorem box27686_29_gram2392_checked : box27686_29_gram2392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2391_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2392_run (by decide +kernel)

private def box27686_29_gram2393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2391_right.bind (run row27686Orientation.signs 22 0x76537632321063b9b3769675b794b3849574b78321739753954384a275a1a471547163715371437142717621))).map Grid.toRows)
private def box27686_29_gram2393_run0 : Option (Grid 12) := box27686_29_gram2393_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2393_run0_eq : (box27686_29_gram2391_right.bind (run row27686Orientation.signs 22 0x76537632321063b9b3769675b794b3849574b78321739753954384a275a1a471547163715371437142717621)) = box27686_29_gram2393_run0 := by decide +kernel

private theorem box27686_29_gram2393_run : box27686_29_gram2391_right.bind (run row27686Orientation.signs 22 0x76537632321063b9b3769675b794b3849574b78321739753954384a275a1a471547163715371437142717621) = box27686_29_gram2393_run0 :=
  box27686_29_gram2393_run0_eq

def box27686_29_gram2393 : Tree 12 := .close 22 0x76537632321063b9b3769675b794b3849574b78321739753954384a275a1a471547163715371437142717621
private theorem box27686_29_gram2393_checked : box27686_29_gram2393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2391_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2393_run (by decide +kernel)

def box27686_29_gram2391 : Tree 12 := .split 15 0x61a587a1a62143a761a59574a273817387a175a184a154a182a1a371a621 1 7 (-34842497851675) box27686_29_gram2392 box27686_29_gram2393
private theorem box27686_29_gram2391_checked : box27686_29_gram2391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2389_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2391_run box27686_29_gram2391_left_eq box27686_29_gram2391_right_eq box27686_29_gram2392_checked box27686_29_gram2393_checked

def box27686_29_gram2389 : Tree 12 := .split 32 0x60212130321061a5b794a273827381732173703287a1647197314231a62176219140213032106175a27321739143403176212130321043a787a32173a3717031 1 10 (124953344986881) box27686_29_gram2390 box27686_29_gram2391
private theorem box27686_29_gram2389_checked : box27686_29_gram2389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2388_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2389_run box27686_29_gram2389_left_eq box27686_29_gram2389_right_eq box27686_29_gram2390_checked box27686_29_gram2391_checked

private def box27686_29_gram2394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2388_right.bind (run row27686Orientation.signs 31 0x64a5a62161a5a62176212130321061a5a2732130321021733210b7949731a62121303210a27382738173217391432130321043a787a32173a37143717031))).map Grid.toRows)
private def box27686_29_gram2394_run0 : Option (Grid 12) := box27686_29_gram2394_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2394_run0_eq : (box27686_29_gram2388_right.bind (run row27686Orientation.signs 31 0x64a5a62161a5a62176212130321061a5a2732130321021733210b7949731a62121303210a27382738173217391432130321043a787a32173a37143717031)) = box27686_29_gram2394_run0 := by decide +kernel

private theorem box27686_29_gram2394_run : box27686_29_gram2388_right.bind (run row27686Orientation.signs 31 0x64a5a62161a5a62176212130321061a5a2732130321021733210b7949731a62121303210a27382738173217391432130321043a787a32173a37143717031) = box27686_29_gram2394_run0 :=
  box27686_29_gram2394_run0_eq

private def box27686_29_gram2394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2394_run0 0 0 1 10 (124953344986881) false).map Grid.toRows)
private def box27686_29_gram2394_left : Option (Grid 12) := box27686_29_gram2394_leftRows.map Grid.ofRows
private theorem box27686_29_gram2394_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2394_run0 0 0 1 10 (124953344986881) false = box27686_29_gram2394_left := by decide +kernel

private def box27686_29_gram2394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2394_run0 0 0 1 10 (124953344986881) true).map Grid.toRows)
private def box27686_29_gram2394_right : Option (Grid 12) := box27686_29_gram2394_rightRows.map Grid.ofRows
private theorem box27686_29_gram2394_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2394_run0 0 0 1 10 (124953344986881) true = box27686_29_gram2394_right := by decide +kernel

private def box27686_29_gram2395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2394_left.bind (run row27686Orientation.signs 32 0x763276816341649086b963b996b898b6b37661a5b783817387a1b781b3816371a621862176219840964096b898b6b17661a5b7856475b175b1658573817380736352605287a185a184a1b78164715031a621862176219840964084a7b58661a5527381738073605287a185716471537185414031a621862184a743a76475b175617587a382a3a27352738173507387a175a154a182a1a371))).map Grid.toRows)
private def box27686_29_gram2395_run0 : Option (Grid 12) := box27686_29_gram2395_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2395_run0_eq : (box27686_29_gram2394_left.bind (run row27686Orientation.signs 32 0x763276816341649086b963b996b898b6b37661a5b783817387a1b781b3816371a621862176219840964096b898b6b17661a5b7856475b175b1658573817380736352605287a185a184a1b78164715031a621862176219840964084a7b58661a5527381738073605287a185716471537185414031a621862184a743a76475b175617587a382a3a27352738173507387a175a154a182a1a371)) = box27686_29_gram2395_run0 := by decide +kernel

private def box27686_29_gram2395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2395_run0.bind (run row27686Orientation.signs 32 0x763276816341649086b963b996b898b6b37661a5b783817387a1b781b3816371a621862176219840964096b898b6b17661a5b7856475b175b1658573817380736352605287a185a184a1b78164715031a621862176219840))).map Grid.toRows)
private def box27686_29_gram2395_run32 : Option (Grid 12) := box27686_29_gram2395_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2395_run32_eq : (box27686_29_gram2395_run0.bind (run row27686Orientation.signs 32 0x763276816341649086b963b996b898b6b37661a5b783817387a1b781b3816371a621862176219840964096b898b6b17661a5b7856475b175b1658573817380736352605287a185a184a1b78164715031a621862176219840)) = box27686_29_gram2395_run32 := by decide +kernel

private def box27686_29_gram2395_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2395_run32.bind (run row27686Orientation.signs 12 0x763276816341649086b963b996b898b6b37661a5b7838173))).map Grid.toRows)
private def box27686_29_gram2395_run64 : Option (Grid 12) := box27686_29_gram2395_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2395_run64_eq : (box27686_29_gram2395_run32.bind (run row27686Orientation.signs 12 0x763276816341649086b963b996b898b6b37661a5b7838173)) = box27686_29_gram2395_run64 := by decide +kernel

private theorem box27686_29_gram2395_run : box27686_29_gram2394_left.bind (run row27686Orientation.signs 76 0x763276816341649086b963b996b898b6b37661a5b783817387a1b781b3816371a621862176219840964096b898b6b17661a5b7856475b175b1658573817380736352605287a185a184a1b78164715031a621862176219840964084a7b58661a5527381738073605287a185716471537185414031a621862184a743a76475b175617587a382a3a27352738173507387a175a154a182a1a371) = box27686_29_gram2395_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x763276816341649086b963b996b898b6b37661a5b783817387a1b781b3816371a621862176219840964096b898b6b17661a5b7856475b175b1658573817380736352605287a185a184a1b78164715031a621862176219840964084a7b58661a5527381738073605287a185716471537185414031a621862184a743a76475b175617587a382a3a27352738173507387a175a154a182a1a371 box27686_29_gram2395_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x763276816341649086b963b996b898b6b37661a5b783817387a1b781b3816371a621862176219840964096b898b6b17661a5b7856475b175b1658573817380736352605287a185a184a1b78164715031a621862176219840 box27686_29_gram2395_run32_eq (box27686_29_gram2395_run64_eq))

def box27686_29_gram2395 : Tree 12 := .close 76 0x763276816341649086b963b996b898b6b37661a5b783817387a1b781b3816371a621862176219840964096b898b6b17661a5b7856475b175b1658573817380736352605287a185a184a1b78164715031a621862176219840964084a7b58661a5527381738073605287a185716471537185414031a621862184a743a76475b175617587a382a3a27352738173507387a175a154a182a1a371
private theorem box27686_29_gram2395_checked : box27686_29_gram2395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2394_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2395_run (by decide +kernel)

private def box27686_29_gram2396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2394_right.bind (run row27686Orientation.signs 22 0x61a56475b1758573817387a1a6216175b7838173605287a15371403184a743a7957487a382a375a182a1a371))).map Grid.toRows)
private def box27686_29_gram2396_run0 : Option (Grid 12) := box27686_29_gram2396_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2396_run0_eq : (box27686_29_gram2394_right.bind (run row27686Orientation.signs 22 0x61a56475b1758573817387a1a6216175b7838173605287a15371403184a743a7957487a382a375a182a1a371)) = box27686_29_gram2396_run0 := by decide +kernel

private theorem box27686_29_gram2396_run : box27686_29_gram2394_right.bind (run row27686Orientation.signs 22 0x61a56475b1758573817387a1a6216175b7838173605287a15371403184a743a7957487a382a375a182a1a371) = box27686_29_gram2396_run0 :=
  box27686_29_gram2396_run0_eq

private def box27686_29_gram2396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2396_run0 0 0 1 7 (-34842497851675) false).map Grid.toRows)
private def box27686_29_gram2396_left : Option (Grid 12) := box27686_29_gram2396_leftRows.map Grid.ofRows
private theorem box27686_29_gram2396_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2396_run0 0 0 1 7 (-34842497851675) false = box27686_29_gram2396_left := by decide +kernel

private def box27686_29_gram2396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2396_run0 0 0 1 7 (-34842497851675) true).map Grid.toRows)
private def box27686_29_gram2396_right : Option (Grid 12) := box27686_29_gram2396_rightRows.map Grid.ofRows
private theorem box27686_29_gram2396_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2396_run0 0 0 1 7 (-34842497851675) true = box27686_29_gram2396_right := by decide +kernel

private def box27686_29_gram2397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2396_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b176b1938173b162b7819671973186217621984086b996b884a798b696756175b384957487a382a380a3a2732173a0738073985397539743954391439043b16275a1a47184715471a371537143717031862176219640))).map Grid.toRows)
private def box27686_29_gram2397_run0 : Option (Grid 12) := box27686_29_gram2397_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2397_run0_eq : (box27686_29_gram2396_left.bind (run row27686Orientation.signs 32 0x61b8b19898b6b176b1938173b162b7819671973186217621984086b996b884a798b696756175b384957487a382a380a3a2732173a0738073985397539743954391439043b16275a1a47184715471a371537143717031862176219640)) = box27686_29_gram2397_run0 := by decide +kernel

private def box27686_29_gram2397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2397_run0.bind (run row27686Orientation.signs 14 0x61b8b19898b6b176b1938173b162b7819671973186217621984086b9))).map Grid.toRows)
private def box27686_29_gram2397_run32 : Option (Grid 12) := box27686_29_gram2397_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2397_run32_eq : (box27686_29_gram2397_run0.bind (run row27686Orientation.signs 14 0x61b8b19898b6b176b1938173b162b7819671973186217621984086b9)) = box27686_29_gram2397_run32 := by decide +kernel

private theorem box27686_29_gram2397_run : box27686_29_gram2396_left.bind (run row27686Orientation.signs 46 0x61b8b19898b6b176b1938173b162b7819671973186217621984086b996b884a798b696756175b384957487a382a380a3a2732173a0738073985397539743954391439043b16275a1a47184715471a371537143717031862176219640) = box27686_29_gram2397_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x61b8b19898b6b176b1938173b162b7819671973186217621984086b996b884a798b696756175b384957487a382a380a3a2732173a0738073985397539743954391439043b16275a1a47184715471a371537143717031862176219640 box27686_29_gram2397_run0_eq (box27686_29_gram2397_run32_eq)

def box27686_29_gram2397 : Tree 12 := .close 46 0x61b8b19898b6b176b1938173b162b7819671973186217621984086b996b884a798b696756175b384957487a382a380a3a2732173a0738073985397539743954391439043b16275a1a47184715471a371537143717031862176219640
private theorem box27686_29_gram2397_checked : box27686_29_gram2397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2396_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2397_run (by decide +kernel)

private def box27686_29_gram2398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2396_right.bind (run row27686Orientation.signs 24 0xb265b593b2835273b571b3719541b176b1756175b794b384b18497539543914375a184a1b781a4715471537143717621))).map Grid.toRows)
private def box27686_29_gram2398_run0 : Option (Grid 12) := box27686_29_gram2398_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2398_run0_eq : (box27686_29_gram2396_right.bind (run row27686Orientation.signs 24 0xb265b593b2835273b571b3719541b176b1756175b794b384b18497539543914375a184a1b781a4715471537143717621)) = box27686_29_gram2398_run0 := by decide +kernel

private theorem box27686_29_gram2398_run : box27686_29_gram2396_right.bind (run row27686Orientation.signs 24 0xb265b593b2835273b571b3719541b176b1756175b794b384b18497539543914375a184a1b781a4715471537143717621) = box27686_29_gram2398_run0 :=
  box27686_29_gram2398_run0_eq

def box27686_29_gram2398 : Tree 12 := .close 24 0xb265b593b2835273b571b3719541b176b1756175b794b384b18497539543914375a184a1b781a4715471537143717621
private theorem box27686_29_gram2398_checked : box27686_29_gram2398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2396_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2398_run (by decide +kernel)

def box27686_29_gram2396 : Tree 12 := .split 22 0x61a56475b1758573817387a1a6216175b7838173605287a15371403184a743a7957487a382a375a182a1a371 1 7 (-34842497851675) box27686_29_gram2397 box27686_29_gram2398
private theorem box27686_29_gram2396_checked : box27686_29_gram2396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2394_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2396_run box27686_29_gram2396_left_eq box27686_29_gram2396_right_eq box27686_29_gram2397_checked box27686_29_gram2398_checked

def box27686_29_gram2394 : Tree 12 := .split 31 0x64a5a62161a5a62176212130321061a5a2732130321021733210b7949731a62121303210a27382738173217391432130321043a787a32173a37143717031 1 10 (124953344986881) box27686_29_gram2395 box27686_29_gram2396
private theorem box27686_29_gram2394_checked : box27686_29_gram2394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2388_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2394_run box27686_29_gram2394_left_eq box27686_29_gram2394_right_eq box27686_29_gram2395_checked box27686_29_gram2396_checked

def box27686_29_gram2388 : Tree 12 := .split 5 0x5031a471547153714371 3 7 (39001679325525) box27686_29_gram2389 box27686_29_gram2394
private theorem box27686_29_gram2388_checked : box27686_29_gram2388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2382_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2388_run box27686_29_gram2388_left_eq box27686_29_gram2388_right_eq box27686_29_gram2389_checked box27686_29_gram2394_checked

def box27686_29_gram2382 : Tree 12 := .split 16 0x61a5a62161a5a62161a5a62161a5a62161a5765363525371527387a175a154a1 1 7 (-40357871039510) box27686_29_gram2383 box27686_29_gram2388
theorem box27686_29_gram2382_checked : box27686_29_gram2382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2381_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2382_run box27686_29_gram2382_left_eq box27686_29_gram2382_right_eq box27686_29_gram2383_checked box27686_29_gram2388_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
