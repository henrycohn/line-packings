module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

/-! # Gram checks for row 18909 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_5_gram66_run : box18909_5_gram40_right.bind (run row18909Orientation.signs 0 0x0) = box18909_5_gram40_right :=
  run_from_zero row18909Orientation.signs 0 box18909_5_gram40_right

private def box18909_5_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram40_right 0 0 1 9 (50091510373168) false).map Grid.toRows)
private def box18909_5_gram66_left : Option (Grid 12) := box18909_5_gram66_leftRows.map Grid.ofRows
private theorem box18909_5_gram66_left_eq : splitChild? row18909Orientation.signs box18909_5_gram40_right 0 0 1 9 (50091510373168) false = box18909_5_gram66_left := by decide +kernel

private def box18909_5_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram40_right 0 0 1 9 (50091510373168) true).map Grid.toRows)
private def box18909_5_gram66_right : Option (Grid 12) := box18909_5_gram66_rightRows.map Grid.ofRows
private theorem box18909_5_gram66_right_eq : splitChild? row18909Orientation.signs box18909_5_gram40_right 0 0 1 9 (50091510373168) true = box18909_5_gram66_right := by decide +kernel

private def box18909_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram66_left.bind (run row18909Orientation.signs 10 0x6092905192315031213032106194215374915391))).map Grid.toRows)
private def box18909_5_gram67_run0 : Option (Grid 12) := box18909_5_gram67_run0Rows.map Grid.ofRows
private theorem box18909_5_gram67_run0_eq : (box18909_5_gram66_left.bind (run row18909Orientation.signs 10 0x6092905192315031213032106194215374915391)) = box18909_5_gram67_run0 := by decide +kernel

private theorem box18909_5_gram67_run : box18909_5_gram66_left.bind (run row18909Orientation.signs 10 0x6092905192315031213032106194215374915391) = box18909_5_gram67_run0 :=
  box18909_5_gram67_run0_eq

private def box18909_5_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram67_run0 0 0 5 9 (25474531467689) false).map Grid.toRows)
private def box18909_5_gram67_left : Option (Grid 12) := box18909_5_gram67_leftRows.map Grid.ofRows
private theorem box18909_5_gram67_left_eq : splitChild? row18909Orientation.signs box18909_5_gram67_run0 0 0 5 9 (25474531467689) false = box18909_5_gram67_left := by decide +kernel

private def box18909_5_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram67_run0 0 0 5 9 (25474531467689) true).map Grid.toRows)
private def box18909_5_gram67_right : Option (Grid 12) := box18909_5_gram67_rightRows.map Grid.ofRows
private theorem box18909_5_gram67_right_eq : splitChild? row18909Orientation.signs box18909_5_gram67_run0 0 0 5 9 (25474531467689) true = box18909_5_gram67_right := by decide +kernel

private def box18909_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram67_left.bind (run row18909Orientation.signs 24 0x649161727691213032106172769176532153639272916390213061203210729692532153609290519231502121303210))).map Grid.toRows)
private def box18909_5_gram68_run0 : Option (Grid 12) := box18909_5_gram68_run0Rows.map Grid.ofRows
private theorem box18909_5_gram68_run0_eq : (box18909_5_gram67_left.bind (run row18909Orientation.signs 24 0x649161727691213032106172769176532153639272916390213061203210729692532153609290519231502121303210)) = box18909_5_gram68_run0 := by decide +kernel

private theorem box18909_5_gram68_run : box18909_5_gram67_left.bind (run row18909Orientation.signs 24 0x649161727691213032106172769176532153639272916390213061203210729692532153609290519231502121303210) = box18909_5_gram68_run0 :=
  box18909_5_gram68_run0_eq

private def box18909_5_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram68_run0 0 0 3 9 (-38702802434024) false).map Grid.toRows)
private def box18909_5_gram68_left : Option (Grid 12) := box18909_5_gram68_leftRows.map Grid.ofRows
private theorem box18909_5_gram68_left_eq : splitChild? row18909Orientation.signs box18909_5_gram68_run0 0 0 3 9 (-38702802434024) false = box18909_5_gram68_left := by decide +kernel

private def box18909_5_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram68_run0 0 0 3 9 (-38702802434024) true).map Grid.toRows)
private def box18909_5_gram68_right : Option (Grid 12) := box18909_5_gram68_rightRows.map Grid.ofRows
private theorem box18909_5_gram68_right_eq : splitChild? row18909Orientation.signs box18909_5_gram68_run0 0 0 3 9 (-38702802434024) true = box18909_5_gram68_right := by decide +kernel

private def box18909_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram68_left.bind (run row18909Orientation.signs 5 0x61726397729672939253))).map Grid.toRows)
private def box18909_5_gram69_run0 : Option (Grid 12) := box18909_5_gram69_run0Rows.map Grid.ofRows
private theorem box18909_5_gram69_run0_eq : (box18909_5_gram68_left.bind (run row18909Orientation.signs 5 0x61726397729672939253)) = box18909_5_gram69_run0 := by decide +kernel

private theorem box18909_5_gram69_run : box18909_5_gram68_left.bind (run row18909Orientation.signs 5 0x61726397729672939253) = box18909_5_gram69_run0 :=
  box18909_5_gram69_run0_eq

private def box18909_5_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram69_run0 0 0 1 9 (34537532305427) false).map Grid.toRows)
private def box18909_5_gram69_left : Option (Grid 12) := box18909_5_gram69_leftRows.map Grid.ofRows
private theorem box18909_5_gram69_left_eq : splitChild? row18909Orientation.signs box18909_5_gram69_run0 0 0 1 9 (34537532305427) false = box18909_5_gram69_left := by decide +kernel

private def box18909_5_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram69_run0 0 0 1 9 (34537532305427) true).map Grid.toRows)
private def box18909_5_gram69_right : Option (Grid 12) := box18909_5_gram69_rightRows.map Grid.ofRows
private theorem box18909_5_gram69_right_eq : splitChild? row18909Orientation.signs box18909_5_gram69_run0 0 0 1 9 (34537532305427) true = box18909_5_gram69_right := by decide +kernel

private def box18909_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram69_left.bind (run row18909Orientation.signs 32 0x829682739853875392538762953275327691729186319231823153218650854081402130321082b6b29672962196b9a5925361727691659163917291a971405192315031502186708740853021303210729661947193709321536172603276917491549163915391729192319031))).map Grid.toRows)
private def box18909_5_gram70_run0 : Option (Grid 12) := box18909_5_gram70_run0Rows.map Grid.ofRows
private theorem box18909_5_gram70_run0_eq : (box18909_5_gram69_left.bind (run row18909Orientation.signs 32 0x829682739853875392538762953275327691729186319231823153218650854081402130321082b6b29672962196b9a5925361727691659163917291a971405192315031502186708740853021303210729661947193709321536172603276917491549163915391729192319031)) = box18909_5_gram70_run0 := by decide +kernel

private def box18909_5_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram70_run0.bind (run row18909Orientation.signs 23 0x829682739853875392538762953275327691729186319231823153218650854081402130321082b6b29672962196))).map Grid.toRows)
private def box18909_5_gram70_run32 : Option (Grid 12) := box18909_5_gram70_run32Rows.map Grid.ofRows
private theorem box18909_5_gram70_run32_eq : (box18909_5_gram70_run0.bind (run row18909Orientation.signs 23 0x829682739853875392538762953275327691729186319231823153218650854081402130321082b6b29672962196)) = box18909_5_gram70_run32 := by decide +kernel

private theorem box18909_5_gram70_run : box18909_5_gram69_left.bind (run row18909Orientation.signs 55 0x829682739853875392538762953275327691729186319231823153218650854081402130321082b6b29672962196b9a5925361727691659163917291a971405192315031502186708740853021303210729661947193709321536172603276917491549163915391729192319031) = box18909_5_gram70_run32 :=
  run_from_eq row18909Orientation.signs 32 23 0x829682739853875392538762953275327691729186319231823153218650854081402130321082b6b29672962196b9a5925361727691659163917291a971405192315031502186708740853021303210729661947193709321536172603276917491549163915391729192319031 box18909_5_gram70_run0_eq (box18909_5_gram70_run32_eq)

def box18909_5_gram70 : Tree 12 := .close 55 0x829682739853875392538762953275327691729186319231823153218650854081402130321082b6b29672962196b9a5925361727691659163917291a971405192315031502186708740853021303210729661947193709321536172603276917491549163915391729192319031
private theorem box18909_5_gram70_checked : box18909_5_gram70.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram69_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram70_run (by decide +kernel)

private def box18909_5_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram69_right.bind (run row18909Orientation.signs 3 0x219661946491))).map Grid.toRows)
private def box18909_5_gram71_run0 : Option (Grid 12) := box18909_5_gram71_run0Rows.map Grid.ofRows
private theorem box18909_5_gram71_run0_eq : (box18909_5_gram69_right.bind (run row18909Orientation.signs 3 0x219661946491)) = box18909_5_gram71_run0 := by decide +kernel

private theorem box18909_5_gram71_run : box18909_5_gram69_right.bind (run row18909Orientation.signs 3 0x219661946491) = box18909_5_gram71_run0 :=
  box18909_5_gram71_run0_eq

def box18909_5_gram71 : Tree 12 := .close 3 0x219661946491
private theorem box18909_5_gram71_checked : box18909_5_gram71.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram69_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram71_run (by decide +kernel)

def box18909_5_gram69 : Tree 12 := .split 5 0x61726397729672939253 1 9 (34537532305427) box18909_5_gram70 box18909_5_gram71
private theorem box18909_5_gram69_checked : box18909_5_gram69.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram68_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram69_run box18909_5_gram69_left_eq box18909_5_gram69_right_eq box18909_5_gram70_checked box18909_5_gram71_checked

private def box18909_5_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram68_right.bind (run row18909Orientation.signs 4 0x3120219661949173))).map Grid.toRows)
private def box18909_5_gram72_run0 : Option (Grid 12) := box18909_5_gram72_run0Rows.map Grid.ofRows
private theorem box18909_5_gram72_run0_eq : (box18909_5_gram68_right.bind (run row18909Orientation.signs 4 0x3120219661949173)) = box18909_5_gram72_run0 := by decide +kernel

private theorem box18909_5_gram72_run : box18909_5_gram68_right.bind (run row18909Orientation.signs 4 0x3120219661949173) = box18909_5_gram72_run0 :=
  box18909_5_gram72_run0_eq

def box18909_5_gram72 : Tree 12 := .close 4 0x3120219661949173
private theorem box18909_5_gram72_checked : box18909_5_gram72.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram68_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram72_run (by decide +kernel)

def box18909_5_gram68 : Tree 12 := .split 24 0x649161727691213032106172769176532153639272916390213061203210729692532153609290519231502121303210 3 9 (-38702802434024) box18909_5_gram69 box18909_5_gram72
private theorem box18909_5_gram68_checked : box18909_5_gram68.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram67_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram68_run box18909_5_gram68_left_eq box18909_5_gram68_right_eq box18909_5_gram69_checked box18909_5_gram72_checked

private def box18909_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram67_right.bind (run row18909Orientation.signs 32 0x219661949253647261729132769172919231423193212130321072964296649392532153639261727691729192312130612032104395769372939253215363926092549153919251639021303210))).map Grid.toRows)
private def box18909_5_gram73_run0 : Option (Grid 12) := box18909_5_gram73_run0Rows.map Grid.ofRows
private theorem box18909_5_gram73_run0_eq : (box18909_5_gram67_right.bind (run row18909Orientation.signs 32 0x219661949253647261729132769172919231423193212130321072964296649392532153639261727691729192312130612032104395769372939253215363926092549153919251639021303210)) = box18909_5_gram73_run0 := by decide +kernel

private def box18909_5_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram73_run0.bind (run row18909Orientation.signs 7 0x2196619492536472617291327691))).map Grid.toRows)
private def box18909_5_gram73_run32 : Option (Grid 12) := box18909_5_gram73_run32Rows.map Grid.ofRows
private theorem box18909_5_gram73_run32_eq : (box18909_5_gram73_run0.bind (run row18909Orientation.signs 7 0x2196619492536472617291327691)) = box18909_5_gram73_run32 := by decide +kernel

private theorem box18909_5_gram73_run : box18909_5_gram67_right.bind (run row18909Orientation.signs 39 0x219661949253647261729132769172919231423193212130321072964296649392532153639261727691729192312130612032104395769372939253215363926092549153919251639021303210) = box18909_5_gram73_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x219661949253647261729132769172919231423193212130321072964296649392532153639261727691729192312130612032104395769372939253215363926092549153919251639021303210 box18909_5_gram73_run0_eq (box18909_5_gram73_run32_eq)

def box18909_5_gram73 : Tree 12 := .close 39 0x219661949253647261729132769172919231423193212130321072964296649392532153639261727691729192312130612032104395769372939253215363926092549153919251639021303210
private theorem box18909_5_gram73_checked : box18909_5_gram73.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram67_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram73_run (by decide +kernel)

def box18909_5_gram67 : Tree 12 := .split 10 0x6092905192315031213032106194215374915391 5 9 (25474531467689) box18909_5_gram68 box18909_5_gram73
private theorem box18909_5_gram67_checked : box18909_5_gram67.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram66_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram67_run box18909_5_gram67_left_eq box18909_5_gram67_right_eq box18909_5_gram68_checked box18909_5_gram73_checked

private def box18909_5_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram66_right.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_5_gram74_run0 : Option (Grid 12) := box18909_5_gram74_run0Rows.map Grid.ofRows
private theorem box18909_5_gram74_run0_eq : (box18909_5_gram66_right.bind (run row18909Orientation.signs 1 0x9031)) = box18909_5_gram74_run0 := by decide +kernel

private theorem box18909_5_gram74_run : box18909_5_gram66_right.bind (run row18909Orientation.signs 1 0x9031) = box18909_5_gram74_run0 :=
  box18909_5_gram74_run0_eq

private def box18909_5_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram74_run0 0 0 5 9 (25474531467689) false).map Grid.toRows)
private def box18909_5_gram74_left : Option (Grid 12) := box18909_5_gram74_leftRows.map Grid.ofRows
private theorem box18909_5_gram74_left_eq : splitChild? row18909Orientation.signs box18909_5_gram74_run0 0 0 5 9 (25474531467689) false = box18909_5_gram74_left := by decide +kernel

private def box18909_5_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram74_run0 0 0 5 9 (25474531467689) true).map Grid.toRows)
private def box18909_5_gram74_right : Option (Grid 12) := box18909_5_gram74_rightRows.map Grid.ofRows
private theorem box18909_5_gram74_right_eq : splitChild? row18909Orientation.signs box18909_5_gram74_run0 0 0 5 9 (25474531467689) true = box18909_5_gram74_right := by decide +kernel

private def box18909_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram74_left.bind (run row18909Orientation.signs 10 0x3210639060922130321043959253215354915391))).map Grid.toRows)
private def box18909_5_gram75_run0 : Option (Grid 12) := box18909_5_gram75_run0Rows.map Grid.ofRows
private theorem box18909_5_gram75_run0_eq : (box18909_5_gram74_left.bind (run row18909Orientation.signs 10 0x3210639060922130321043959253215354915391)) = box18909_5_gram75_run0 := by decide +kernel

private theorem box18909_5_gram75_run : box18909_5_gram74_left.bind (run row18909Orientation.signs 10 0x3210639060922130321043959253215354915391) = box18909_5_gram75_run0 :=
  box18909_5_gram75_run0_eq

private def box18909_5_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram75_run0 0 0 3 9 (-38702802434024) false).map Grid.toRows)
private def box18909_5_gram75_left : Option (Grid 12) := box18909_5_gram75_leftRows.map Grid.ofRows
private theorem box18909_5_gram75_left_eq : splitChild? row18909Orientation.signs box18909_5_gram75_run0 0 0 3 9 (-38702802434024) false = box18909_5_gram75_left := by decide +kernel

private def box18909_5_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram75_run0 0 0 3 9 (-38702802434024) true).map Grid.toRows)
private def box18909_5_gram75_right : Option (Grid 12) := box18909_5_gram75_rightRows.map Grid.ofRows
private theorem box18909_5_gram75_right_eq : splitChild? row18909Orientation.signs box18909_5_gram75_run0 0 0 3 9 (-38702802434024) true = box18909_5_gram75_right := by decide +kernel

private def box18909_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram75_left.bind (run row18909Orientation.signs 21 0x326121303210219661946493619392636352659163912130321061946593649361932153639253914391))).map Grid.toRows)
private def box18909_5_gram76_run0 : Option (Grid 12) := box18909_5_gram76_run0Rows.map Grid.ofRows
private theorem box18909_5_gram76_run0_eq : (box18909_5_gram75_left.bind (run row18909Orientation.signs 21 0x326121303210219661946493619392636352659163912130321061946593649361932153639253914391)) = box18909_5_gram76_run0 := by decide +kernel

private theorem box18909_5_gram76_run : box18909_5_gram75_left.bind (run row18909Orientation.signs 21 0x326121303210219661946493619392636352659163912130321061946593649361932153639253914391) = box18909_5_gram76_run0 :=
  box18909_5_gram76_run0_eq

def box18909_5_gram76 : Tree 12 := .close 21 0x326121303210219661946493619392636352659163912130321061946593649361932153639253914391
private theorem box18909_5_gram76_checked : box18909_5_gram76.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram75_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram76_run (by decide +kernel)

private def box18909_5_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram75_right.bind (run row18909Orientation.signs 24 0x312021966193926363526591639132102196619465936493617263527691659461947693649372936193925363924391))).map Grid.toRows)
private def box18909_5_gram77_run0 : Option (Grid 12) := box18909_5_gram77_run0Rows.map Grid.ofRows
private theorem box18909_5_gram77_run0_eq : (box18909_5_gram75_right.bind (run row18909Orientation.signs 24 0x312021966193926363526591639132102196619465936493617263527691659461947693649372936193925363924391)) = box18909_5_gram77_run0 := by decide +kernel

private theorem box18909_5_gram77_run : box18909_5_gram75_right.bind (run row18909Orientation.signs 24 0x312021966193926363526591639132102196619465936493617263527691659461947693649372936193925363924391) = box18909_5_gram77_run0 :=
  box18909_5_gram77_run0_eq

def box18909_5_gram77 : Tree 12 := .close 24 0x312021966193926363526591639132102196619465936493617263527691659461947693649372936193925363924391
private theorem box18909_5_gram77_checked : box18909_5_gram77.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram75_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram77_run (by decide +kernel)

def box18909_5_gram75 : Tree 12 := .split 10 0x3210639060922130321043959253215354915391 3 9 (-38702802434024) box18909_5_gram76 box18909_5_gram77
private theorem box18909_5_gram75_checked : box18909_5_gram75.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram74_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram75_run box18909_5_gram75_left_eq box18909_5_gram75_right_eq box18909_5_gram76_checked box18909_5_gram77_checked

private def box18909_5_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram74_right.bind (run row18909Orientation.signs 5 0x60924395925354919051))).map Grid.toRows)
private def box18909_5_gram78_run0 : Option (Grid 12) := box18909_5_gram78_run0Rows.map Grid.ofRows
private theorem box18909_5_gram78_run0_eq : (box18909_5_gram74_right.bind (run row18909Orientation.signs 5 0x60924395925354919051)) = box18909_5_gram78_run0 := by decide +kernel

private theorem box18909_5_gram78_run : box18909_5_gram74_right.bind (run row18909Orientation.signs 5 0x60924395925354919051) = box18909_5_gram78_run0 :=
  box18909_5_gram78_run0_eq

private def box18909_5_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram78_run0 0 0 3 9 (-38702802434024) false).map Grid.toRows)
private def box18909_5_gram78_left : Option (Grid 12) := box18909_5_gram78_leftRows.map Grid.ofRows
private theorem box18909_5_gram78_left_eq : splitChild? row18909Orientation.signs box18909_5_gram78_run0 0 0 3 9 (-38702802434024) false = box18909_5_gram78_left := by decide +kernel

private def box18909_5_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram78_run0 0 0 3 9 (-38702802434024) true).map Grid.toRows)
private def box18909_5_gram78_right : Option (Grid 12) := box18909_5_gram78_rightRows.map Grid.ofRows
private theorem box18909_5_gram78_right_eq : splitChild? row18909Orientation.signs box18909_5_gram78_run0 0 0 3 9 (-38702802434024) true = box18909_5_gram78_right := by decide +kernel

private def box18909_5_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram78_left.bind (run row18909Orientation.signs 8 0x61946593649361936392639092534391))).map Grid.toRows)
private def box18909_5_gram79_run0 : Option (Grid 12) := box18909_5_gram79_run0Rows.map Grid.ofRows
private theorem box18909_5_gram79_run0_eq : (box18909_5_gram78_left.bind (run row18909Orientation.signs 8 0x61946593649361936392639092534391)) = box18909_5_gram79_run0 := by decide +kernel

private theorem box18909_5_gram79_run : box18909_5_gram78_left.bind (run row18909Orientation.signs 8 0x61946593649361936392639092534391) = box18909_5_gram79_run0 :=
  box18909_5_gram79_run0_eq

private def box18909_5_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram79_run0 0 0 1 9 (65645488440909) false).map Grid.toRows)
private def box18909_5_gram79_left : Option (Grid 12) := box18909_5_gram79_leftRows.map Grid.ofRows
private theorem box18909_5_gram79_left_eq : splitChild? row18909Orientation.signs box18909_5_gram79_run0 0 0 1 9 (65645488440909) false = box18909_5_gram79_left := by decide +kernel

private def box18909_5_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram79_run0 0 0 1 9 (65645488440909) true).map Grid.toRows)
private def box18909_5_gram79_right : Option (Grid 12) := box18909_5_gram79_rightRows.map Grid.ofRows
private theorem box18909_5_gram79_right_eq : splitChild? row18909Orientation.signs box18909_5_gram79_run0 0 0 1 9 (65645488440909) true = box18909_5_gram79_right := by decide +kernel

private def box18909_5_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram79_left.bind (run row18909Orientation.signs 13 0x2196619561946453925363526152653265915491639153914391))).map Grid.toRows)
private def box18909_5_gram80_run0 : Option (Grid 12) := box18909_5_gram80_run0Rows.map Grid.ofRows
private theorem box18909_5_gram80_run0_eq : (box18909_5_gram79_left.bind (run row18909Orientation.signs 13 0x2196619561946453925363526152653265915491639153914391)) = box18909_5_gram80_run0 := by decide +kernel

private theorem box18909_5_gram80_run : box18909_5_gram79_left.bind (run row18909Orientation.signs 13 0x2196619561946453925363526152653265915491639153914391) = box18909_5_gram80_run0 :=
  box18909_5_gram80_run0_eq

def box18909_5_gram80 : Tree 12 := .close 13 0x2196619561946453925363526152653265915491639153914391
private theorem box18909_5_gram80_checked : box18909_5_gram80.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram79_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram80_run (by decide +kernel)

private def box18909_5_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram79_right.bind (run row18909Orientation.signs 8 0x91656194645361526532659163915391))).map Grid.toRows)
private def box18909_5_gram81_run0 : Option (Grid 12) := box18909_5_gram81_run0Rows.map Grid.ofRows
private theorem box18909_5_gram81_run0_eq : (box18909_5_gram79_right.bind (run row18909Orientation.signs 8 0x91656194645361526532659163915391)) = box18909_5_gram81_run0 := by decide +kernel

private theorem box18909_5_gram81_run : box18909_5_gram79_right.bind (run row18909Orientation.signs 8 0x91656194645361526532659163915391) = box18909_5_gram81_run0 :=
  box18909_5_gram81_run0_eq

def box18909_5_gram81 : Tree 12 := .close 8 0x91656194645361526532659163915391
private theorem box18909_5_gram81_checked : box18909_5_gram81.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram79_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram81_run (by decide +kernel)

def box18909_5_gram79 : Tree 12 := .split 8 0x61946593649361936392639092534391 1 9 (65645488440909) box18909_5_gram80 box18909_5_gram81
private theorem box18909_5_gram79_checked : box18909_5_gram79.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram78_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram79_run box18909_5_gram79_left_eq box18909_5_gram79_right_eq box18909_5_gram80_checked box18909_5_gram81_checked

private def box18909_5_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram78_right.bind (run row18909Orientation.signs 19 0x3120219661526532659163913210619465936493619363922130321092532153539143916390))).map Grid.toRows)
private def box18909_5_gram82_run0 : Option (Grid 12) := box18909_5_gram82_run0Rows.map Grid.ofRows
private theorem box18909_5_gram82_run0_eq : (box18909_5_gram78_right.bind (run row18909Orientation.signs 19 0x3120219661526532659163913210619465936493619363922130321092532153539143916390)) = box18909_5_gram82_run0 := by decide +kernel

private theorem box18909_5_gram82_run : box18909_5_gram78_right.bind (run row18909Orientation.signs 19 0x3120219661526532659163913210619465936493619363922130321092532153539143916390) = box18909_5_gram82_run0 :=
  box18909_5_gram82_run0_eq

def box18909_5_gram82 : Tree 12 := .close 19 0x3120219661526532659163913210619465936493619363922130321092532153539143916390
private theorem box18909_5_gram82_checked : box18909_5_gram82.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram78_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram82_run (by decide +kernel)

def box18909_5_gram78 : Tree 12 := .split 5 0x60924395925354919051 3 9 (-38702802434024) box18909_5_gram79 box18909_5_gram82
private theorem box18909_5_gram78_checked : box18909_5_gram78.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram74_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram78_run box18909_5_gram78_left_eq box18909_5_gram78_right_eq box18909_5_gram79_checked box18909_5_gram82_checked

def box18909_5_gram74 : Tree 12 := .split 1 0x9031 5 9 (25474531467689) box18909_5_gram75 box18909_5_gram78
private theorem box18909_5_gram74_checked : box18909_5_gram74.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram66_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram74_run box18909_5_gram74_left_eq box18909_5_gram74_right_eq box18909_5_gram75_checked box18909_5_gram78_checked

def box18909_5_gram66 : Tree 12 := .split 0 0x0 1 9 (50091510373168) box18909_5_gram67 box18909_5_gram74
theorem box18909_5_gram66_checked : box18909_5_gram66.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram40_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram66_run box18909_5_gram66_left_eq box18909_5_gram66_right_eq box18909_5_gram67_checked box18909_5_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
