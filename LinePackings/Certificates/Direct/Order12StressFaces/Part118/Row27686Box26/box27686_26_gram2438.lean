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
private def box27686_26_gram2438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2437_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_26_gram2438_run0 : Option (Grid 12) := box27686_26_gram2438_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2438_run0_eq : (box27686_26_gram2437_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_26_gram2438_run0 := by decide +kernel

private theorem box27686_26_gram2438_run : box27686_26_gram2437_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_26_gram2438_run0 :=
  box27686_26_gram2438_run0_eq

private def box27686_26_gram2438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2438_run0 0 0 3 7 (102649413516536) false).map Grid.toRows)
private def box27686_26_gram2438_left : Option (Grid 12) := box27686_26_gram2438_leftRows.map Grid.ofRows
private theorem box27686_26_gram2438_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2438_run0 0 0 3 7 (102649413516536) false = box27686_26_gram2438_left := by decide +kernel

private def box27686_26_gram2438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2438_run0 0 0 3 7 (102649413516536) true).map Grid.toRows)
private def box27686_26_gram2438_right : Option (Grid 12) := box27686_26_gram2438_rightRows.map Grid.ofRows
private theorem box27686_26_gram2438_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2438_run0 0 0 3 7 (102649413516536) true = box27686_26_gram2438_right := by decide +kernel

private def box27686_26_gram2439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2438_left.bind (run row27686Orientation.signs 4 0x9541914343717031))).map Grid.toRows)
private def box27686_26_gram2439_run0 : Option (Grid 12) := box27686_26_gram2439_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2439_run0_eq : (box27686_26_gram2438_left.bind (run row27686Orientation.signs 4 0x9541914343717031)) = box27686_26_gram2439_run0 := by decide +kernel

private theorem box27686_26_gram2439_run : box27686_26_gram2438_left.bind (run row27686Orientation.signs 4 0x9541914343717031) = box27686_26_gram2439_run0 :=
  box27686_26_gram2439_run0_eq

private def box27686_26_gram2439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2439_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram2439_left : Option (Grid 12) := box27686_26_gram2439_leftRows.map Grid.ofRows
private theorem box27686_26_gram2439_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2439_run0 0 0 1 10 (129547090978453) false = box27686_26_gram2439_left := by decide +kernel

private def box27686_26_gram2439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2439_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram2439_right : Option (Grid 12) := box27686_26_gram2439_rightRows.map Grid.ofRows
private theorem box27686_26_gram2439_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2439_run0 0 0 1 10 (129547090978453) true = box27686_26_gram2439_right := by decide +kernel

private def box27686_26_gram2440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2439_left.bind (run row27686Orientation.signs 1 0x5073))).map Grid.toRows)
private def box27686_26_gram2440_run0 : Option (Grid 12) := box27686_26_gram2440_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2440_run0_eq : (box27686_26_gram2439_left.bind (run row27686Orientation.signs 1 0x5073)) = box27686_26_gram2440_run0 := by decide +kernel

private theorem box27686_26_gram2440_run : box27686_26_gram2439_left.bind (run row27686Orientation.signs 1 0x5073) = box27686_26_gram2440_run0 :=
  box27686_26_gram2440_run0_eq

private def box27686_26_gram2440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2440_run0 0 0 1 7 (-61474421511911) false).map Grid.toRows)
private def box27686_26_gram2440_left : Option (Grid 12) := box27686_26_gram2440_leftRows.map Grid.ofRows
private theorem box27686_26_gram2440_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2440_run0 0 0 1 7 (-61474421511911) false = box27686_26_gram2440_left := by decide +kernel

private def box27686_26_gram2440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2440_run0 0 0 1 7 (-61474421511911) true).map Grid.toRows)
private def box27686_26_gram2440_right : Option (Grid 12) := box27686_26_gram2440_rightRows.map Grid.ofRows
private theorem box27686_26_gram2440_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2440_run0 0 0 1 7 (-61474421511911) true = box27686_26_gram2440_right := by decide +kernel

private def box27686_26_gram2441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2440_left.bind (run row27686Orientation.signs 31 0x76538043637284a076538043637284a076538043637284a03270807354715371a0517051403184a743a787a3a07375a1a471a37143713271973175317031))).map Grid.toRows)
private def box27686_26_gram2441_run0 : Option (Grid 12) := box27686_26_gram2441_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2441_run0_eq : (box27686_26_gram2440_left.bind (run row27686Orientation.signs 31 0x76538043637284a076538043637284a076538043637284a03270807354715371a0517051403184a743a787a3a07375a1a471a37143713271973175317031)) = box27686_26_gram2441_run0 := by decide +kernel

private theorem box27686_26_gram2441_run : box27686_26_gram2440_left.bind (run row27686Orientation.signs 31 0x76538043637284a076538043637284a076538043637284a03270807354715371a0517051403184a743a787a3a07375a1a471a37143713271973175317031) = box27686_26_gram2441_run0 :=
  box27686_26_gram2441_run0_eq

private def box27686_26_gram2441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2441_run0 0 0 3 7 (96753532718449) false).map Grid.toRows)
private def box27686_26_gram2441_left : Option (Grid 12) := box27686_26_gram2441_leftRows.map Grid.ofRows
private theorem box27686_26_gram2441_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2441_run0 0 0 3 7 (96753532718449) false = box27686_26_gram2441_left := by decide +kernel

private def box27686_26_gram2441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2441_run0 0 0 3 7 (96753532718449) true).map Grid.toRows)
private def box27686_26_gram2441_right : Option (Grid 12) := box27686_26_gram2441_rightRows.map Grid.ofRows
private theorem box27686_26_gram2441_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2441_run0 0 0 3 7 (96753532718449) true = box27686_26_gram2441_right := by decide +kernel

private def box27686_26_gram2442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2441_left.bind (run row27686Orientation.signs 32 0x98b696758621762186b996b8967561758621762182a0984061a580737653635287a19571a62184a097408193a2738073954391436372615295714031213043a787a384935273a073765391436372a3715371703132709840))).map Grid.toRows)
private def box27686_26_gram2442_run0 : Option (Grid 12) := box27686_26_gram2442_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2442_run0_eq : (box27686_26_gram2441_left.bind (run row27686Orientation.signs 32 0x98b696758621762186b996b8967561758621762182a0984061a580737653635287a19571a62184a097408193a2738073954391436372615295714031213043a787a384935273a073765391436372a3715371703132709840)) = box27686_26_gram2442_run0 := by decide +kernel

private def box27686_26_gram2442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2442_run0.bind (run row27686Orientation.signs 12 0x98b696758621762186b996b8967561758621762182a09840))).map Grid.toRows)
private def box27686_26_gram2442_run32 : Option (Grid 12) := box27686_26_gram2442_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2442_run32_eq : (box27686_26_gram2442_run0.bind (run row27686Orientation.signs 12 0x98b696758621762186b996b8967561758621762182a09840)) = box27686_26_gram2442_run32 := by decide +kernel

private theorem box27686_26_gram2442_run : box27686_26_gram2441_left.bind (run row27686Orientation.signs 44 0x98b696758621762186b996b8967561758621762182a0984061a580737653635287a19571a62184a097408193a2738073954391436372615295714031213043a787a384935273a073765391436372a3715371703132709840) = box27686_26_gram2442_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b696758621762186b996b8967561758621762182a0984061a580737653635287a19571a62184a097408193a2738073954391436372615295714031213043a787a384935273a073765391436372a3715371703132709840 box27686_26_gram2442_run0_eq (box27686_26_gram2442_run32_eq)

def box27686_26_gram2442 : Tree 12 := .close 44 0x98b696758621762186b996b8967561758621762182a0984061a580737653635287a19571a62184a097408193a2738073954391436372615295714031213043a787a384935273a073765391436372a3715371703132709840
private theorem box27686_26_gram2442_checked : box27686_26_gram2442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2441_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2442_run (by decide +kernel)

private def box27686_26_gram2443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2441_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759843954395718621762184a082a09740213043a761758193a0738073914361527632a271a451a3515431403187a032709840213043a7a2735273807376536372a3716371537132717531703187a0))).map Grid.toRows)
private def box27686_26_gram2443_run0 : Option (Grid 12) := box27686_26_gram2443_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2443_run0_eq : (box27686_26_gram2441_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759843954395718621762184a082a09740213043a761758193a0738073914361527632a271a451a3515431403187a032709840213043a7a2735273807376536372a3716371537132717531703187a0)) = box27686_26_gram2443_run0 := by decide +kernel

private def box27686_26_gram2443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2443_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b6967563759843954395718621762184a082a0))).map Grid.toRows)
private def box27686_26_gram2443_run32 : Option (Grid 12) := box27686_26_gram2443_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2443_run32_eq : (box27686_26_gram2443_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b6967563759843954395718621762184a082a0)) = box27686_26_gram2443_run32 := by decide +kernel

private theorem box27686_26_gram2443_run : box27686_26_gram2441_right.bind (run row27686Orientation.signs 45 0x63b996b8b39898b6967563759843954395718621762184a082a09740213043a761758193a0738073914361527632a271a451a3515431403187a032709840213043a7a2735273807376536372a3716371537132717531703187a0) = box27686_26_gram2443_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b6967563759843954395718621762184a082a09740213043a761758193a0738073914361527632a271a451a3515431403187a032709840213043a7a2735273807376536372a3716371537132717531703187a0 box27686_26_gram2443_run0_eq (box27686_26_gram2443_run32_eq)

def box27686_26_gram2443 : Tree 12 := .close 45 0x63b996b8b39898b6967563759843954395718621762184a082a09740213043a761758193a0738073914361527632a271a451a3515431403187a032709840213043a7a2735273807376536372a3716371537132717531703187a0
private theorem box27686_26_gram2443_checked : box27686_26_gram2443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2441_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2443_run (by decide +kernel)

def box27686_26_gram2441 : Tree 12 := .split 31 0x76538043637284a076538043637284a076538043637284a03270807354715371a0517051403184a743a787a3a07375a1a471a37143713271973175317031 3 7 (96753532718449) box27686_26_gram2442 box27686_26_gram2443
private theorem box27686_26_gram2441_checked : box27686_26_gram2441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2440_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2441_run box27686_26_gram2441_left_eq box27686_26_gram2441_right_eq box27686_26_gram2442_checked box27686_26_gram2443_checked

private def box27686_26_gram2444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2440_right.bind (run row27686Orientation.signs 7 0x403184a743a787a375a1a471a371))).map Grid.toRows)
private def box27686_26_gram2444_run0 : Option (Grid 12) := box27686_26_gram2444_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2444_run0_eq : (box27686_26_gram2440_right.bind (run row27686Orientation.signs 7 0x403184a743a787a375a1a471a371)) = box27686_26_gram2444_run0 := by decide +kernel

private theorem box27686_26_gram2444_run : box27686_26_gram2440_right.bind (run row27686Orientation.signs 7 0x403184a743a787a375a1a471a371) = box27686_26_gram2444_run0 :=
  box27686_26_gram2444_run0_eq

private def box27686_26_gram2444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2444_run0 0 0 3 7 (96753532718449) false).map Grid.toRows)
private def box27686_26_gram2444_left : Option (Grid 12) := box27686_26_gram2444_leftRows.map Grid.ofRows
private theorem box27686_26_gram2444_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2444_run0 0 0 3 7 (96753532718449) false = box27686_26_gram2444_left := by decide +kernel

private def box27686_26_gram2444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2444_run0 0 0 3 7 (96753532718449) true).map Grid.toRows)
private def box27686_26_gram2444_right : Option (Grid 12) := box27686_26_gram2444_rightRows.map Grid.ofRows
private theorem box27686_26_gram2444_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2444_run0 0 0 3 7 (96753532718449) true = box27686_26_gram2444_right := by decide +kernel

private def box27686_26_gram2445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2444_left.bind (run row27686Orientation.signs 20 0x6372765363729840217376539143637284a0327032a787a3a073807376536372a371537170313270))).map Grid.toRows)
private def box27686_26_gram2445_run0 : Option (Grid 12) := box27686_26_gram2445_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2445_run0_eq : (box27686_26_gram2444_left.bind (run row27686Orientation.signs 20 0x6372765363729840217376539143637284a0327032a787a3a073807376536372a371537170313270)) = box27686_26_gram2445_run0 := by decide +kernel

private theorem box27686_26_gram2445_run : box27686_26_gram2444_left.bind (run row27686Orientation.signs 20 0x6372765363729840217376539143637284a0327032a787a3a073807376536372a371537170313270) = box27686_26_gram2445_run0 :=
  box27686_26_gram2445_run0_eq

private def box27686_26_gram2445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2445_run0 0 0 1 10 (123887935485335) false).map Grid.toRows)
private def box27686_26_gram2445_left : Option (Grid 12) := box27686_26_gram2445_leftRows.map Grid.ofRows
private theorem box27686_26_gram2445_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2445_run0 0 0 1 10 (123887935485335) false = box27686_26_gram2445_left := by decide +kernel

private def box27686_26_gram2445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2445_run0 0 0 1 10 (123887935485335) true).map Grid.toRows)
private def box27686_26_gram2445_right : Option (Grid 12) := box27686_26_gram2445_rightRows.map Grid.ofRows
private theorem box27686_26_gram2445_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2445_run0 0 0 1 10 (123887935485335) true = box27686_26_gram2445_right := by decide +kernel

private def box27686_26_gram2446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2445_left.bind (run row27686Orientation.signs 32 0x862182a021a086b996b8967586756175978385738273984387a185a19571a051974150318621762184a061a581938573a653765395439143635295715371403121a043a79783a27382735273a073807375a154a1a471a371a051))).map Grid.toRows)
private def box27686_26_gram2446_run0 : Option (Grid 12) := box27686_26_gram2446_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2446_run0_eq : (box27686_26_gram2445_left.bind (run row27686Orientation.signs 32 0x862182a021a086b996b8967586756175978385738273984387a185a19571a051974150318621762184a061a581938573a653765395439143635295715371403121a043a79783a27382735273a073807375a154a1a471a371a051)) = box27686_26_gram2446_run0 := by decide +kernel

private def box27686_26_gram2446_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2446_run0.bind (run row27686Orientation.signs 13 0x862182a021a086b996b8967586756175978385738273984387a1))).map Grid.toRows)
private def box27686_26_gram2446_run32 : Option (Grid 12) := box27686_26_gram2446_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2446_run32_eq : (box27686_26_gram2446_run0.bind (run row27686Orientation.signs 13 0x862182a021a086b996b8967586756175978385738273984387a1)) = box27686_26_gram2446_run32 := by decide +kernel

private theorem box27686_26_gram2446_run : box27686_26_gram2445_left.bind (run row27686Orientation.signs 45 0x862182a021a086b996b8967586756175978385738273984387a185a19571a051974150318621762184a061a581938573a653765395439143635295715371403121a043a79783a27382735273a073807375a154a1a471a371a051) = box27686_26_gram2446_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x862182a021a086b996b8967586756175978385738273984387a185a19571a051974150318621762184a061a581938573a653765395439143635295715371403121a043a79783a27382735273a073807375a154a1a471a371a051 box27686_26_gram2446_run0_eq (box27686_26_gram2446_run32_eq)

def box27686_26_gram2446 : Tree 12 := .close 45 0x862182a021a086b996b8967586756175978385738273984387a185a19571a051974150318621762184a061a581938573a653765395439143635295715371403121a043a79783a27382735273a073807375a154a1a471a371a051
private theorem box27686_26_gram2446_checked : box27686_26_gram2446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2445_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2446_run (by decide +kernel)

private def box27686_26_gram2447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2445_right.bind (run row27686Orientation.signs 32 0x826186b996b89675867561758273984387a185a1957197418621762184a061a58193857382738073a6537653914363525371213043a732a7527375a1a471a371a051))).map Grid.toRows)
private def box27686_26_gram2447_run0 : Option (Grid 12) := box27686_26_gram2447_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2447_run0_eq : (box27686_26_gram2445_right.bind (run row27686Orientation.signs 32 0x826186b996b89675867561758273984387a185a1957197418621762184a061a58193857382738073a6537653914363525371213043a732a7527375a1a471a371a051)) = box27686_26_gram2447_run0 := by decide +kernel

private def box27686_26_gram2447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2447_run0.bind (run row27686Orientation.signs 1 0x8261))).map Grid.toRows)
private def box27686_26_gram2447_run32 : Option (Grid 12) := box27686_26_gram2447_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2447_run32_eq : (box27686_26_gram2447_run0.bind (run row27686Orientation.signs 1 0x8261)) = box27686_26_gram2447_run32 := by decide +kernel

private theorem box27686_26_gram2447_run : box27686_26_gram2445_right.bind (run row27686Orientation.signs 33 0x826186b996b89675867561758273984387a185a1957197418621762184a061a58193857382738073a6537653914363525371213043a732a7527375a1a471a371a051) = box27686_26_gram2447_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x826186b996b89675867561758273984387a185a1957197418621762184a061a58193857382738073a6537653914363525371213043a732a7527375a1a471a371a051 box27686_26_gram2447_run0_eq (box27686_26_gram2447_run32_eq)

def box27686_26_gram2447 : Tree 12 := .close 33 0x826186b996b89675867561758273984387a185a1957197418621762184a061a58193857382738073a6537653914363525371213043a732a7527375a1a471a371a051
private theorem box27686_26_gram2447_checked : box27686_26_gram2447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2445_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2447_run (by decide +kernel)

def box27686_26_gram2445 : Tree 12 := .split 20 0x6372765363729840217376539143637284a0327032a787a3a073807376536372a371537170313270 1 10 (123887935485335) box27686_26_gram2446 box27686_26_gram2447
private theorem box27686_26_gram2445_checked : box27686_26_gram2445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2444_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2445_run box27686_26_gram2445_left_eq box27686_26_gram2445_right_eq box27686_26_gram2446_checked box27686_26_gram2447_checked

private def box27686_26_gram2448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2444_right.bind (run row27686Orientation.signs 15 0x63727653637276536372914332709840213032a780739753a37153717031))).map Grid.toRows)
private def box27686_26_gram2448_run0 : Option (Grid 12) := box27686_26_gram2448_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2448_run0_eq : (box27686_26_gram2444_right.bind (run row27686Orientation.signs 15 0x63727653637276536372914332709840213032a780739753a37153717031)) = box27686_26_gram2448_run0 := by decide +kernel

private theorem box27686_26_gram2448_run : box27686_26_gram2444_right.bind (run row27686Orientation.signs 15 0x63727653637276536372914332709840213032a780739753a37153717031) = box27686_26_gram2448_run0 :=
  box27686_26_gram2448_run0_eq

private def box27686_26_gram2448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2448_run0 0 0 1 10 (123887935485335) false).map Grid.toRows)
private def box27686_26_gram2448_left : Option (Grid 12) := box27686_26_gram2448_leftRows.map Grid.ofRows
private theorem box27686_26_gram2448_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2448_run0 0 0 1 10 (123887935485335) false = box27686_26_gram2448_left := by decide +kernel

private def box27686_26_gram2448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2448_run0 0 0 1 10 (123887935485335) true).map Grid.toRows)
private def box27686_26_gram2448_right : Option (Grid 12) := box27686_26_gram2448_rightRows.map Grid.ofRows
private theorem box27686_26_gram2448_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2448_run0 0 0 1 10 (123887935485335) true = box27686_26_gram2448_right := by decide +kernel

private def box27686_26_gram2449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2448_left.bind (run row27686Orientation.signs 32 0x862182a021a086b996b8967586756175978385738273984387a185a19571a051974150318621762184a061a581938573a653765395439143635252a19571537198a082a021a0a94043a7a2735273a07375a154a1a471a371a051))).map Grid.toRows)
private def box27686_26_gram2449_run0 : Option (Grid 12) := box27686_26_gram2449_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2449_run0_eq : (box27686_26_gram2448_left.bind (run row27686Orientation.signs 32 0x862182a021a086b996b8967586756175978385738273984387a185a19571a051974150318621762184a061a581938573a653765395439143635252a19571537198a082a021a0a94043a7a2735273a07375a154a1a471a371a051)) = box27686_26_gram2449_run0 := by decide +kernel

private def box27686_26_gram2449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2449_run0.bind (run row27686Orientation.signs 13 0x862182a021a086b996b8967586756175978385738273984387a1))).map Grid.toRows)
private def box27686_26_gram2449_run32 : Option (Grid 12) := box27686_26_gram2449_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2449_run32_eq : (box27686_26_gram2449_run0.bind (run row27686Orientation.signs 13 0x862182a021a086b996b8967586756175978385738273984387a1)) = box27686_26_gram2449_run32 := by decide +kernel

private theorem box27686_26_gram2449_run : box27686_26_gram2448_left.bind (run row27686Orientation.signs 45 0x862182a021a086b996b8967586756175978385738273984387a185a19571a051974150318621762184a061a581938573a653765395439143635252a19571537198a082a021a0a94043a7a2735273a07375a154a1a471a371a051) = box27686_26_gram2449_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x862182a021a086b996b8967586756175978385738273984387a185a19571a051974150318621762184a061a581938573a653765395439143635252a19571537198a082a021a0a94043a7a2735273a07375a154a1a471a371a051 box27686_26_gram2449_run0_eq (box27686_26_gram2449_run32_eq)

def box27686_26_gram2449 : Tree 12 := .close 45 0x862182a021a086b996b8967586756175978385738273984387a185a19571a051974150318621762184a061a581938573a653765395439143635252a19571537198a082a021a0a94043a7a2735273a07375a154a1a471a371a051
private theorem box27686_26_gram2449_checked : box27686_26_gram2449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2448_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2449_run (by decide +kernel)

private def box27686_26_gram2450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2448_right.bind (run row27686Orientation.signs 32 0x862182a0213086b996b896756175a27398439571a051974150318621762184a082a0327061a5849381938073a65395439143635252a195715371a2717051213043a732a787a3a2735273a07375a154a1a471a371a051))).map Grid.toRows)
private def box27686_26_gram2450_run0 : Option (Grid 12) := box27686_26_gram2450_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2450_run0_eq : (box27686_26_gram2448_right.bind (run row27686Orientation.signs 32 0x862182a0213086b996b896756175a27398439571a051974150318621762184a082a0327061a5849381938073a65395439143635252a195715371a2717051213043a732a787a3a2735273a07375a154a1a471a371a051)) = box27686_26_gram2450_run0 := by decide +kernel

private def box27686_26_gram2450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2450_run0.bind (run row27686Orientation.signs 11 0x862182a0213086b996b896756175a27398439571a051))).map Grid.toRows)
private def box27686_26_gram2450_run32 : Option (Grid 12) := box27686_26_gram2450_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2450_run32_eq : (box27686_26_gram2450_run0.bind (run row27686Orientation.signs 11 0x862182a0213086b996b896756175a27398439571a051)) = box27686_26_gram2450_run32 := by decide +kernel

private theorem box27686_26_gram2450_run : box27686_26_gram2448_right.bind (run row27686Orientation.signs 43 0x862182a0213086b996b896756175a27398439571a051974150318621762184a082a0327061a5849381938073a65395439143635252a195715371a2717051213043a732a787a3a2735273a07375a154a1a471a371a051) = box27686_26_gram2450_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x862182a0213086b996b896756175a27398439571a051974150318621762184a082a0327061a5849381938073a65395439143635252a195715371a2717051213043a732a787a3a2735273a07375a154a1a471a371a051 box27686_26_gram2450_run0_eq (box27686_26_gram2450_run32_eq)

def box27686_26_gram2450 : Tree 12 := .close 43 0x862182a0213086b996b896756175a27398439571a051974150318621762184a082a0327061a5849381938073a65395439143635252a195715371a2717051213043a732a787a3a2735273a07375a154a1a471a371a051
private theorem box27686_26_gram2450_checked : box27686_26_gram2450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2448_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2450_run (by decide +kernel)

def box27686_26_gram2448 : Tree 12 := .split 15 0x63727653637276536372914332709840213032a780739753a37153717031 1 10 (123887935485335) box27686_26_gram2449 box27686_26_gram2450
private theorem box27686_26_gram2448_checked : box27686_26_gram2448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2444_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2448_run box27686_26_gram2448_left_eq box27686_26_gram2448_right_eq box27686_26_gram2449_checked box27686_26_gram2450_checked

def box27686_26_gram2444 : Tree 12 := .split 7 0x403184a743a787a375a1a471a371 3 7 (96753532718449) box27686_26_gram2445 box27686_26_gram2448
private theorem box27686_26_gram2444_checked : box27686_26_gram2444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2440_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2444_run box27686_26_gram2444_left_eq box27686_26_gram2444_right_eq box27686_26_gram2445_checked box27686_26_gram2448_checked

def box27686_26_gram2440 : Tree 12 := .split 1 0x5073 1 7 (-61474421511911) box27686_26_gram2441 box27686_26_gram2444
private theorem box27686_26_gram2440_checked : box27686_26_gram2440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2439_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2440_run box27686_26_gram2440_left_eq box27686_26_gram2440_right_eq box27686_26_gram2441_checked box27686_26_gram2444_checked

private def box27686_26_gram2451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2439_right.bind (run row27686Orientation.signs 3 0x3270507375a1))).map Grid.toRows)
private def box27686_26_gram2451_run0 : Option (Grid 12) := box27686_26_gram2451_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2451_run0_eq : (box27686_26_gram2439_right.bind (run row27686Orientation.signs 3 0x3270507375a1)) = box27686_26_gram2451_run0 := by decide +kernel

private theorem box27686_26_gram2451_run : box27686_26_gram2439_right.bind (run row27686Orientation.signs 3 0x3270507375a1) = box27686_26_gram2451_run0 :=
  box27686_26_gram2451_run0_eq

private def box27686_26_gram2451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2451_run0 0 0 1 7 (-61474421511911) false).map Grid.toRows)
private def box27686_26_gram2451_left : Option (Grid 12) := box27686_26_gram2451_leftRows.map Grid.ofRows
private theorem box27686_26_gram2451_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2451_run0 0 0 1 7 (-61474421511911) false = box27686_26_gram2451_left := by decide +kernel

private def box27686_26_gram2451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2451_run0 0 0 1 7 (-61474421511911) true).map Grid.toRows)
private def box27686_26_gram2451_right : Option (Grid 12) := box27686_26_gram2451_rightRows.map Grid.ofRows
private theorem box27686_26_gram2451_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2451_run0 0 0 1 7 (-61474421511911) true = box27686_26_gram2451_right := by decide +kernel

private def box27686_26_gram2452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2451_left.bind (run row27686Orientation.signs 32 0x108380728162826182a086b996b898b696756175984380438621762184a082a086b99675617598438043762184a061a5804395719741a62184a084938193807376539543914363526152a271403198a0a940213043a787a352736372a3514351a0519541503140313270765363725471537170513270a27380737653637275a1a471a37143713271705175317031))).map Grid.toRows)
private def box27686_26_gram2452_run0 : Option (Grid 12) := box27686_26_gram2452_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2452_run0_eq : (box27686_26_gram2451_left.bind (run row27686Orientation.signs 32 0x108380728162826182a086b996b898b696756175984380438621762184a082a086b99675617598438043762184a061a5804395719741a62184a084938193807376539543914363526152a271403198a0a940213043a787a352736372a3514351a0519541503140313270765363725471537170513270a27380737653637275a1a471a37143713271705175317031)) = box27686_26_gram2452_run0 := by decide +kernel

private def box27686_26_gram2452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2452_run0.bind (run row27686Orientation.signs 32 0x108380728162826182a086b996b898b696756175984380438621762184a082a086b99675617598438043762184a061a5804395719741a62184a084938193807376539543914363526152a2714031))).map Grid.toRows)
private def box27686_26_gram2452_run32 : Option (Grid 12) := box27686_26_gram2452_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2452_run32_eq : (box27686_26_gram2452_run0.bind (run row27686Orientation.signs 32 0x108380728162826182a086b996b898b696756175984380438621762184a082a086b99675617598438043762184a061a5804395719741a62184a084938193807376539543914363526152a2714031)) = box27686_26_gram2452_run32 := by decide +kernel

private def box27686_26_gram2452_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2452_run32.bind (run row27686Orientation.signs 7 0x108380728162826182a086b996b8))).map Grid.toRows)
private def box27686_26_gram2452_run64 : Option (Grid 12) := box27686_26_gram2452_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2452_run64_eq : (box27686_26_gram2452_run32.bind (run row27686Orientation.signs 7 0x108380728162826182a086b996b8)) = box27686_26_gram2452_run64 := by decide +kernel

private theorem box27686_26_gram2452_run : box27686_26_gram2451_left.bind (run row27686Orientation.signs 71 0x108380728162826182a086b996b898b696756175984380438621762184a082a086b99675617598438043762184a061a5804395719741a62184a084938193807376539543914363526152a271403198a0a940213043a787a352736372a3514351a0519541503140313270765363725471537170513270a27380737653637275a1a471a37143713271705175317031) = box27686_26_gram2452_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x108380728162826182a086b996b898b696756175984380438621762184a082a086b99675617598438043762184a061a5804395719741a62184a084938193807376539543914363526152a271403198a0a940213043a787a352736372a3514351a0519541503140313270765363725471537170513270a27380737653637275a1a471a37143713271705175317031 box27686_26_gram2452_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x108380728162826182a086b996b898b696756175984380438621762184a082a086b99675617598438043762184a061a5804395719741a62184a084938193807376539543914363526152a2714031 box27686_26_gram2452_run32_eq (box27686_26_gram2452_run64_eq))

def box27686_26_gram2452 : Tree 12 := .close 71 0x108380728162826182a086b996b898b696756175984380438621762184a082a086b99675617598438043762184a061a5804395719741a62184a084938193807376539543914363526152a271403198a0a940213043a787a352736372a3514351a0519541503140313270765363725471537170513270a27380737653637275a1a471a37143713271705175317031
private theorem box27686_26_gram2452_checked : box27686_26_gram2452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2451_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2452_run (by decide +kernel)

private def box27686_26_gram2453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2451_right.bind (run row27686Orientation.signs 12 0x76536372327054715371705143a732a775a1a471a3717031))).map Grid.toRows)
private def box27686_26_gram2453_run0 : Option (Grid 12) := box27686_26_gram2453_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2453_run0_eq : (box27686_26_gram2451_right.bind (run row27686Orientation.signs 12 0x76536372327054715371705143a732a775a1a471a3717031)) = box27686_26_gram2453_run0 := by decide +kernel

private theorem box27686_26_gram2453_run : box27686_26_gram2451_right.bind (run row27686Orientation.signs 12 0x76536372327054715371705143a732a775a1a471a3717031) = box27686_26_gram2453_run0 :=
  box27686_26_gram2453_run0_eq

private def box27686_26_gram2453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2453_run0 0 0 3 7 (96753532718449) false).map Grid.toRows)
private def box27686_26_gram2453_left : Option (Grid 12) := box27686_26_gram2453_leftRows.map Grid.ofRows
private theorem box27686_26_gram2453_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2453_run0 0 0 3 7 (96753532718449) false = box27686_26_gram2453_left := by decide +kernel

private def box27686_26_gram2453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2453_run0 0 0 3 7 (96753532718449) true).map Grid.toRows)
private def box27686_26_gram2453_right : Option (Grid 12) := box27686_26_gram2453_rightRows.map Grid.ofRows
private theorem box27686_26_gram2453_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2453_run0 0 0 3 7 (96753532718449) true = box27686_26_gram2453_right := by decide +kernel

private def box27686_26_gram2454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2453_left.bind (run row27686Orientation.signs 32 0x862186b996b898b6967182618621762186b9967561757621984061a5849381937653a62198a084a0a9402130a27382738073975395439143637261529571a051503140313270213084a743a732a787a3527397539143a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram2454_run0 : Option (Grid 12) := box27686_26_gram2454_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2454_run0_eq : (box27686_26_gram2453_left.bind (run row27686Orientation.signs 32 0x862186b996b898b6967182618621762186b9967561757621984061a5849381937653a62198a084a0a9402130a27382738073975395439143637261529571a051503140313270213084a743a732a787a3527397539143a3715371437170313270)) = box27686_26_gram2454_run0 := by decide +kernel

private def box27686_26_gram2454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2454_run0.bind (run row27686Orientation.signs 16 0x862186b996b898b6967182618621762186b9967561757621984061a584938193))).map Grid.toRows)
private def box27686_26_gram2454_run32 : Option (Grid 12) := box27686_26_gram2454_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2454_run32_eq : (box27686_26_gram2454_run0.bind (run row27686Orientation.signs 16 0x862186b996b898b6967182618621762186b9967561757621984061a584938193)) = box27686_26_gram2454_run32 := by decide +kernel

private theorem box27686_26_gram2454_run : box27686_26_gram2453_left.bind (run row27686Orientation.signs 48 0x862186b996b898b6967182618621762186b9967561757621984061a5849381937653a62198a084a0a9402130a27382738073975395439143637261529571a051503140313270213084a743a732a787a3527397539143a3715371437170313270) = box27686_26_gram2454_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x862186b996b898b6967182618621762186b9967561757621984061a5849381937653a62198a084a0a9402130a27382738073975395439143637261529571a051503140313270213084a743a732a787a3527397539143a3715371437170313270 box27686_26_gram2454_run0_eq (box27686_26_gram2454_run32_eq)

def box27686_26_gram2454 : Tree 12 := .close 48 0x862186b996b898b6967182618621762186b9967561757621984061a5849381937653a62198a084a0a9402130a27382738073975395439143637261529571a051503140313270213084a743a732a787a3527397539143a3715371437170313270
private theorem box27686_26_gram2454_checked : box27686_26_gram2454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2453_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2454_run (by decide +kernel)

private def box27686_26_gram2455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2453_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a59675a6718621762182a0984086b99675617584938193762198a084a0a94021308273807397537653954391436352615252a19571a271a0515431503140313270213084a743a732a787a3a2735273975391436372a371537143717031))).map Grid.toRows)
private def box27686_26_gram2455_run0 : Option (Grid 12) := box27686_26_gram2455_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2455_run0_eq : (box27686_26_gram2453_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a59675a6718621762182a0984086b99675617584938193762198a084a0a94021308273807397537653954391436352615252a19571a271a0515431503140313270213084a743a732a787a3a2735273975391436372a371537143717031)) = box27686_26_gram2455_run0 := by decide +kernel

private def box27686_26_gram2455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2455_run0.bind (run row27686Orientation.signs 21 0x81628132826186b996b898b661a59675a6718621762182a0984086b99675617584938193762198a084a0))).map Grid.toRows)
private def box27686_26_gram2455_run32 : Option (Grid 12) := box27686_26_gram2455_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2455_run32_eq : (box27686_26_gram2455_run0.bind (run row27686Orientation.signs 21 0x81628132826186b996b898b661a59675a6718621762182a0984086b99675617584938193762198a084a0)) = box27686_26_gram2455_run32 := by decide +kernel

private theorem box27686_26_gram2455_run : box27686_26_gram2453_right.bind (run row27686Orientation.signs 53 0x81628132826186b996b898b661a59675a6718621762182a0984086b99675617584938193762198a084a0a94021308273807397537653954391436352615252a19571a271a0515431503140313270213084a743a732a787a3a2735273975391436372a371537143717031) = box27686_26_gram2455_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x81628132826186b996b898b661a59675a6718621762182a0984086b99675617584938193762198a084a0a94021308273807397537653954391436352615252a19571a271a0515431503140313270213084a743a732a787a3a2735273975391436372a371537143717031 box27686_26_gram2455_run0_eq (box27686_26_gram2455_run32_eq)

def box27686_26_gram2455 : Tree 12 := .close 53 0x81628132826186b996b898b661a59675a6718621762182a0984086b99675617584938193762198a084a0a94021308273807397537653954391436352615252a19571a271a0515431503140313270213084a743a732a787a3a2735273975391436372a371537143717031
private theorem box27686_26_gram2455_checked : box27686_26_gram2455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2453_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2455_run (by decide +kernel)

def box27686_26_gram2453 : Tree 12 := .split 12 0x76536372327054715371705143a732a775a1a471a3717031 3 7 (96753532718449) box27686_26_gram2454 box27686_26_gram2455
private theorem box27686_26_gram2453_checked : box27686_26_gram2453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2451_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2453_run box27686_26_gram2453_left_eq box27686_26_gram2453_right_eq box27686_26_gram2454_checked box27686_26_gram2455_checked

def box27686_26_gram2451 : Tree 12 := .split 3 0x3270507375a1 1 7 (-61474421511911) box27686_26_gram2452 box27686_26_gram2453
private theorem box27686_26_gram2451_checked : box27686_26_gram2451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2439_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2451_run box27686_26_gram2451_left_eq box27686_26_gram2451_right_eq box27686_26_gram2452_checked box27686_26_gram2453_checked

def box27686_26_gram2439 : Tree 12 := .split 4 0x9541914343717031 1 10 (129547090978453) box27686_26_gram2440 box27686_26_gram2451
private theorem box27686_26_gram2439_checked : box27686_26_gram2439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2438_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2439_run box27686_26_gram2439_left_eq box27686_26_gram2439_right_eq box27686_26_gram2440_checked box27686_26_gram2451_checked

private def box27686_26_gram2456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2438_right.bind (run row27686Orientation.signs 5 0xa2735073a37132717531))).map Grid.toRows)
private def box27686_26_gram2456_run0 : Option (Grid 12) := box27686_26_gram2456_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2456_run0_eq : (box27686_26_gram2438_right.bind (run row27686Orientation.signs 5 0xa2735073a37132717531)) = box27686_26_gram2456_run0 := by decide +kernel

private theorem box27686_26_gram2456_run : box27686_26_gram2438_right.bind (run row27686Orientation.signs 5 0xa2735073a37132717531) = box27686_26_gram2456_run0 :=
  box27686_26_gram2456_run0_eq

private def box27686_26_gram2456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2456_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram2456_left : Option (Grid 12) := box27686_26_gram2456_leftRows.map Grid.ofRows
private theorem box27686_26_gram2456_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2456_run0 0 0 1 10 (129547090978453) false = box27686_26_gram2456_left := by decide +kernel

private def box27686_26_gram2456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2456_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram2456_right : Option (Grid 12) := box27686_26_gram2456_rightRows.map Grid.ofRows
private theorem box27686_26_gram2456_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2456_run0 0 0 1 10 (129547090978453) true = box27686_26_gram2456_right := by decide +kernel

private def box27686_26_gram2457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2456_left.bind (run row27686Orientation.signs 2 0x75a1a051))).map Grid.toRows)
private def box27686_26_gram2457_run0 : Option (Grid 12) := box27686_26_gram2457_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2457_run0_eq : (box27686_26_gram2456_left.bind (run row27686Orientation.signs 2 0x75a1a051)) = box27686_26_gram2457_run0 := by decide +kernel

private theorem box27686_26_gram2457_run : box27686_26_gram2456_left.bind (run row27686Orientation.signs 2 0x75a1a051) = box27686_26_gram2457_run0 :=
  box27686_26_gram2457_run0_eq

private def box27686_26_gram2457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2457_run0 0 0 1 7 (-61474421511911) false).map Grid.toRows)
private def box27686_26_gram2457_left : Option (Grid 12) := box27686_26_gram2457_leftRows.map Grid.ofRows
private theorem box27686_26_gram2457_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2457_run0 0 0 1 7 (-61474421511911) false = box27686_26_gram2457_left := by decide +kernel

private def box27686_26_gram2457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2457_run0 0 0 1 7 (-61474421511911) true).map Grid.toRows)
private def box27686_26_gram2457_right : Option (Grid 12) := box27686_26_gram2457_rightRows.map Grid.ofRows
private theorem box27686_26_gram2457_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2457_run0 0 0 1 7 (-61474421511911) true = box27686_26_gram2457_right := by decide +kernel

private def box27686_26_gram2458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2457_left.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_26_gram2458_run0 : Option (Grid 12) := box27686_26_gram2458_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2458_run0_eq : (box27686_26_gram2457_left.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_26_gram2458_run0 := by decide +kernel

private theorem box27686_26_gram2458_run : box27686_26_gram2457_left.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_26_gram2458_run0 :=
  box27686_26_gram2458_run0_eq

def box27686_26_gram2458 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_26_gram2458_checked : box27686_26_gram2458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2457_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2458_run (by decide +kernel)

private def box27686_26_gram2459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2457_right.bind (run row27686Orientation.signs 21 0x804384a08493a051954198a03270a9408073547170515031403143a787a3a07375a1a471a37153717031))).map Grid.toRows)
private def box27686_26_gram2459_run0 : Option (Grid 12) := box27686_26_gram2459_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2459_run0_eq : (box27686_26_gram2457_right.bind (run row27686Orientation.signs 21 0x804384a08493a051954198a03270a9408073547170515031403143a787a3a07375a1a471a37153717031)) = box27686_26_gram2459_run0 := by decide +kernel

private theorem box27686_26_gram2459_run : box27686_26_gram2457_right.bind (run row27686Orientation.signs 21 0x804384a08493a051954198a03270a9408073547170515031403143a787a3a07375a1a471a37153717031) = box27686_26_gram2459_run0 :=
  box27686_26_gram2459_run0_eq

private def box27686_26_gram2459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2459_run0 0 0 3 7 (108545294314623) false).map Grid.toRows)
private def box27686_26_gram2459_left : Option (Grid 12) := box27686_26_gram2459_leftRows.map Grid.ofRows
private theorem box27686_26_gram2459_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2459_run0 0 0 3 7 (108545294314623) false = box27686_26_gram2459_left := by decide +kernel

private def box27686_26_gram2459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2459_run0 0 0 3 7 (108545294314623) true).map Grid.toRows)
private def box27686_26_gram2459_right : Option (Grid 12) := box27686_26_gram2459_rightRows.map Grid.ofRows
private theorem box27686_26_gram2459_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2459_run0 0 0 3 7 (108545294314623) true = box27686_26_gram2459_right := by decide +kernel

private def box27686_26_gram2460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2459_left.bind (run row27686Orientation.signs 32 0x108380a28162826182a086b996b896756175984380438621762184a082a061a5804376a2a27197419541a62184a021308193954391438043615252a1a271403184a03270213043a732a75273a0738043a3715371703184a032709840))).map Grid.toRows)
private def box27686_26_gram2460_run0 : Option (Grid 12) := box27686_26_gram2460_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2460_run0_eq : (box27686_26_gram2459_left.bind (run row27686Orientation.signs 32 0x108380a28162826182a086b996b896756175984380438621762184a082a061a5804376a2a27197419541a62184a021308193954391438043615252a1a271403184a03270213043a732a75273a0738043a3715371703184a032709840)) = box27686_26_gram2460_run0 := by decide +kernel

private def box27686_26_gram2460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2460_run0.bind (run row27686Orientation.signs 14 0x108380a28162826182a086b996b896756175984380438621762184a0))).map Grid.toRows)
private def box27686_26_gram2460_run32 : Option (Grid 12) := box27686_26_gram2460_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2460_run32_eq : (box27686_26_gram2460_run0.bind (run row27686Orientation.signs 14 0x108380a28162826182a086b996b896756175984380438621762184a0)) = box27686_26_gram2460_run32 := by decide +kernel

private theorem box27686_26_gram2460_run : box27686_26_gram2459_left.bind (run row27686Orientation.signs 46 0x108380a28162826182a086b996b896756175984380438621762184a082a061a5804376a2a27197419541a62184a021308193954391438043615252a1a271403184a03270213043a732a75273a0738043a3715371703184a032709840) = box27686_26_gram2460_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x108380a28162826182a086b996b896756175984380438621762184a082a061a5804376a2a27197419541a62184a021308193954391438043615252a1a271403184a03270213043a732a75273a0738043a3715371703184a032709840 box27686_26_gram2460_run0_eq (box27686_26_gram2460_run32_eq)

def box27686_26_gram2460 : Tree 12 := .close 46 0x108380a28162826182a086b996b896756175984380438621762184a082a061a5804376a2a27197419541a62184a021308193954391438043615252a1a271403184a03270213043a732a75273a0738043a3715371703184a032709840
private theorem box27686_26_gram2460_checked : box27686_26_gram2460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2459_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2460_run (by decide +kernel)

private def box27686_26_gram2461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2459_right.bind (run row27686Orientation.signs 32 0x826182a086b996b89675617597539843954380439571a2718621762184a082a0213043a77653914380436152a271a451543184a0327098402130632043a732a75273a0738043a3715371437132717531703184a0))).map Grid.toRows)
private def box27686_26_gram2461_run0 : Option (Grid 12) := box27686_26_gram2461_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2461_run0_eq : (box27686_26_gram2459_right.bind (run row27686Orientation.signs 32 0x826182a086b996b89675617597539843954380439571a2718621762184a082a0213043a77653914380436152a271a451543184a0327098402130632043a732a75273a0738043a3715371437132717531703184a0)) = box27686_26_gram2461_run0 := by decide +kernel

private def box27686_26_gram2461_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2461_run0.bind (run row27686Orientation.signs 10 0x826182a086b996b8967561759753984395438043))).map Grid.toRows)
private def box27686_26_gram2461_run32 : Option (Grid 12) := box27686_26_gram2461_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2461_run32_eq : (box27686_26_gram2461_run0.bind (run row27686Orientation.signs 10 0x826182a086b996b8967561759753984395438043)) = box27686_26_gram2461_run32 := by decide +kernel

private theorem box27686_26_gram2461_run : box27686_26_gram2459_right.bind (run row27686Orientation.signs 42 0x826182a086b996b89675617597539843954380439571a2718621762184a082a0213043a77653914380436152a271a451543184a0327098402130632043a732a75273a0738043a3715371437132717531703184a0) = box27686_26_gram2461_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x826182a086b996b89675617597539843954380439571a2718621762184a082a0213043a77653914380436152a271a451543184a0327098402130632043a732a75273a0738043a3715371437132717531703184a0 box27686_26_gram2461_run0_eq (box27686_26_gram2461_run32_eq)

def box27686_26_gram2461 : Tree 12 := .close 42 0x826182a086b996b89675617597539843954380439571a2718621762184a082a0213043a77653914380436152a271a451543184a0327098402130632043a732a75273a0738043a3715371437132717531703184a0
private theorem box27686_26_gram2461_checked : box27686_26_gram2461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2459_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2461_run (by decide +kernel)

def box27686_26_gram2459 : Tree 12 := .split 21 0x804384a08493a051954198a03270a9408073547170515031403143a787a3a07375a1a471a37153717031 3 7 (108545294314623) box27686_26_gram2460 box27686_26_gram2461
private theorem box27686_26_gram2459_checked : box27686_26_gram2459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2457_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2459_run box27686_26_gram2459_left_eq box27686_26_gram2459_right_eq box27686_26_gram2460_checked box27686_26_gram2461_checked

def box27686_26_gram2457 : Tree 12 := .split 2 0x75a1a051 1 7 (-61474421511911) box27686_26_gram2458 box27686_26_gram2459
private theorem box27686_26_gram2457_checked : box27686_26_gram2457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2456_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2457_run box27686_26_gram2457_left_eq box27686_26_gram2457_right_eq box27686_26_gram2458_checked box27686_26_gram2459_checked

private def box27686_26_gram2462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2456_right.bind (run row27686Orientation.signs 10 0x2130321021303210213032a7a3515031537175a1))).map Grid.toRows)
private def box27686_26_gram2462_run0 : Option (Grid 12) := box27686_26_gram2462_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2462_run0_eq : (box27686_26_gram2456_right.bind (run row27686Orientation.signs 10 0x2130321021303210213032a7a3515031537175a1)) = box27686_26_gram2462_run0 := by decide +kernel

private theorem box27686_26_gram2462_run : box27686_26_gram2456_right.bind (run row27686Orientation.signs 10 0x2130321021303210213032a7a3515031537175a1) = box27686_26_gram2462_run0 :=
  box27686_26_gram2462_run0_eq

private def box27686_26_gram2462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2462_run0 0 0 1 7 (-61474421511911) false).map Grid.toRows)
private def box27686_26_gram2462_left : Option (Grid 12) := box27686_26_gram2462_leftRows.map Grid.ofRows
private theorem box27686_26_gram2462_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2462_run0 0 0 1 7 (-61474421511911) false = box27686_26_gram2462_left := by decide +kernel

private def box27686_26_gram2462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2462_run0 0 0 1 7 (-61474421511911) true).map Grid.toRows)
private def box27686_26_gram2462_right : Option (Grid 12) := box27686_26_gram2462_rightRows.map Grid.ofRows
private theorem box27686_26_gram2462_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2462_run0 0 0 1 7 (-61474421511911) true = box27686_26_gram2462_right := by decide +kernel

private def box27686_26_gram2463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2462_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_26_gram2463_run0 : Option (Grid 12) := box27686_26_gram2463_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2463_run0_eq : (box27686_26_gram2462_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_26_gram2463_run0 := by decide +kernel

private theorem box27686_26_gram2463_run : box27686_26_gram2462_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_26_gram2463_run0 :=
  box27686_26_gram2463_run0_eq

def box27686_26_gram2463 : Tree 12 := .close 2 0xa1757531
private theorem box27686_26_gram2463_checked : box27686_26_gram2463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2462_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2463_run (by decide +kernel)

private def box27686_26_gram2464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2462_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a3829671876182618621762186b996b898b661a5a67196718621762198a0a94086b998b661a596759143a6719571826140318621762182a086b943a79675617597539143a372a271762198a0a9409540213032a761a5a3514351a05150314031a6213270213076a26152957154715371a2715271705195413270213032a780739753914375a1a471a3714371705170313210))).map Grid.toRows)
private def box27686_26_gram2464_run0 : Option (Grid 12) := box27686_26_gram2464_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2464_run0_eq : (box27686_26_gram2462_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a3829671876182618621762186b996b898b661a5a67196718621762198a0a94086b998b661a596759143a6719571826140318621762182a086b943a79675617597539143a372a271762198a0a9409540213032a761a5a3514351a05150314031a6213270213076a26152957154715371a2715271705195413270213032a780739753914375a1a471a3714371705170313210)) = box27686_26_gram2464_run0 := by decide +kernel

private def box27686_26_gram2464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2464_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a3a3829671876182618621762186b996b898b661a5a67196718621762198a0a94086b998b661a596759143a6719571826140318621762182a086b943a79675617597539143a372a271762198a0a94095402130))).map Grid.toRows)
private def box27686_26_gram2464_run32 : Option (Grid 12) := box27686_26_gram2464_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2464_run32_eq : (box27686_26_gram2464_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a3a3829671876182618621762186b996b898b661a5a67196718621762198a0a94086b998b661a596759143a6719571826140318621762182a086b943a79675617597539143a372a271762198a0a94095402130)) = box27686_26_gram2464_run32 := by decide +kernel

private def box27686_26_gram2464_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2464_run32.bind (run row27686Orientation.signs 13 0x409884a798b687a3a3829671876182618621762186b996b898b6))).map Grid.toRows)
private def box27686_26_gram2464_run64 : Option (Grid 12) := box27686_26_gram2464_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2464_run64_eq : (box27686_26_gram2464_run32.bind (run row27686Orientation.signs 13 0x409884a798b687a3a3829671876182618621762186b996b898b6)) = box27686_26_gram2464_run64 := by decide +kernel

private theorem box27686_26_gram2464_run : box27686_26_gram2462_right.bind (run row27686Orientation.signs 77 0x409884a798b687a3a3829671876182618621762186b996b898b661a5a67196718621762198a0a94086b998b661a596759143a6719571826140318621762182a086b943a79675617597539143a372a271762198a0a9409540213032a761a5a3514351a05150314031a6213270213076a26152957154715371a2715271705195413270213032a780739753914375a1a471a3714371705170313210) = box27686_26_gram2464_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x409884a798b687a3a3829671876182618621762186b996b898b661a5a67196718621762198a0a94086b998b661a596759143a6719571826140318621762182a086b943a79675617597539143a372a271762198a0a9409540213032a761a5a3514351a05150314031a6213270213076a26152957154715371a2715271705195413270213032a780739753914375a1a471a3714371705170313210 box27686_26_gram2464_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x409884a798b687a3a3829671876182618621762186b996b898b661a5a67196718621762198a0a94086b998b661a596759143a6719571826140318621762182a086b943a79675617597539143a372a271762198a0a94095402130 box27686_26_gram2464_run32_eq (box27686_26_gram2464_run64_eq))

def box27686_26_gram2464 : Tree 12 := .close 77 0x409884a798b687a3a3829671876182618621762186b996b898b661a5a67196718621762198a0a94086b998b661a596759143a6719571826140318621762182a086b943a79675617597539143a372a271762198a0a9409540213032a761a5a3514351a05150314031a6213270213076a26152957154715371a2715271705195413270213032a780739753914375a1a471a3714371705170313210
private theorem box27686_26_gram2464_checked : box27686_26_gram2464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2462_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2464_run (by decide +kernel)

def box27686_26_gram2462 : Tree 12 := .split 10 0x2130321021303210213032a7a3515031537175a1 1 7 (-61474421511911) box27686_26_gram2463 box27686_26_gram2464
private theorem box27686_26_gram2462_checked : box27686_26_gram2462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2456_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2462_run box27686_26_gram2462_left_eq box27686_26_gram2462_right_eq box27686_26_gram2463_checked box27686_26_gram2464_checked

def box27686_26_gram2456 : Tree 12 := .split 5 0xa2735073a37132717531 1 10 (129547090978453) box27686_26_gram2457 box27686_26_gram2462
private theorem box27686_26_gram2456_checked : box27686_26_gram2456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2438_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2456_run box27686_26_gram2456_left_eq box27686_26_gram2456_right_eq box27686_26_gram2457_checked box27686_26_gram2462_checked

def box27686_26_gram2438 : Tree 12 := .split 1 0x75a1 3 7 (102649413516536) box27686_26_gram2439 box27686_26_gram2456
theorem box27686_26_gram2438_checked : box27686_26_gram2438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2437_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2438_run box27686_26_gram2438_left_eq box27686_26_gram2438_right_eq box27686_26_gram2439_checked box27686_26_gram2456_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
