module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_24_gram2220_run : box27686_24_gram2154_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram2154_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram2154_right

private def box27686_24_gram2220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2154_right 0 0 1 7 (-80764113222508) false).map Grid.toRows)
private def box27686_24_gram2220_left : Option (Grid 12) := box27686_24_gram2220_leftRows.map Grid.ofRows
private theorem box27686_24_gram2220_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2154_right 0 0 1 7 (-80764113222508) false = box27686_24_gram2220_left := by decide +kernel

private def box27686_24_gram2220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2154_right 0 0 1 7 (-80764113222508) true).map Grid.toRows)
private def box27686_24_gram2220_right : Option (Grid 12) := box27686_24_gram2220_rightRows.map Grid.ofRows
private theorem box27686_24_gram2220_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2154_right 0 0 1 7 (-80764113222508) true = box27686_24_gram2220_right := by decide +kernel

private def box27686_24_gram2221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2220_left.bind (run row27686Orientation.signs 3 0x71a571327531))).map Grid.toRows)
private def box27686_24_gram2221_run0 : Option (Grid 12) := box27686_24_gram2221_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2221_run0_eq : (box27686_24_gram2220_left.bind (run row27686Orientation.signs 3 0x71a571327531)) = box27686_24_gram2221_run0 := by decide +kernel

private theorem box27686_24_gram2221_run : box27686_24_gram2220_left.bind (run row27686Orientation.signs 3 0x71a571327531) = box27686_24_gram2221_run0 :=
  box27686_24_gram2221_run0_eq

def box27686_24_gram2221 : Tree 12 := .close 3 0x71a571327531
private theorem box27686_24_gram2221_checked : box27686_24_gram2221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2220_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2221_run (by decide +kernel)

private theorem box27686_24_gram2222_run : box27686_24_gram2220_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram2220_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram2220_right

private def box27686_24_gram2222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2220_right 0 0 3 7 (161120077335500) false).map Grid.toRows)
private def box27686_24_gram2222_left : Option (Grid 12) := box27686_24_gram2222_leftRows.map Grid.ofRows
private theorem box27686_24_gram2222_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2220_right 0 0 3 7 (161120077335500) false = box27686_24_gram2222_left := by decide +kernel

private def box27686_24_gram2222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2220_right 0 0 3 7 (161120077335500) true).map Grid.toRows)
private def box27686_24_gram2222_right : Option (Grid 12) := box27686_24_gram2222_rightRows.map Grid.ofRows
private theorem box27686_24_gram2222_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2220_right 0 0 3 7 (161120077335500) true = box27686_24_gram2222_right := by decide +kernel

private theorem box27686_24_gram2223_run : box27686_24_gram2222_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram2222_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram2222_left

private def box27686_24_gram2223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2222_left 0 0 1 10 (162951414352494) false).map Grid.toRows)
private def box27686_24_gram2223_left : Option (Grid 12) := box27686_24_gram2223_leftRows.map Grid.ofRows
private theorem box27686_24_gram2223_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2222_left 0 0 1 10 (162951414352494) false = box27686_24_gram2223_left := by decide +kernel

private def box27686_24_gram2223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2222_left 0 0 1 10 (162951414352494) true).map Grid.toRows)
private def box27686_24_gram2223_right : Option (Grid 12) := box27686_24_gram2223_rightRows.map Grid.ofRows
private theorem box27686_24_gram2223_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2222_left 0 0 1 10 (162951414352494) true = box27686_24_gram2223_right := by decide +kernel

private theorem box27686_24_gram2224_run : box27686_24_gram2223_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram2223_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram2223_left

private def box27686_24_gram2224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2223_left 0 0 1 7 (-53676137353483) false).map Grid.toRows)
private def box27686_24_gram2224_left : Option (Grid 12) := box27686_24_gram2224_leftRows.map Grid.ofRows
private theorem box27686_24_gram2224_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2223_left 0 0 1 7 (-53676137353483) false = box27686_24_gram2224_left := by decide +kernel

private def box27686_24_gram2224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2223_left 0 0 1 7 (-53676137353483) true).map Grid.toRows)
private def box27686_24_gram2224_right : Option (Grid 12) := box27686_24_gram2224_rightRows.map Grid.ofRows
private theorem box27686_24_gram2224_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2223_left 0 0 1 7 (-53676137353483) true = box27686_24_gram2224_right := by decide +kernel

private def box27686_24_gram2225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2224_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531))).map Grid.toRows)
private def box27686_24_gram2225_run0 : Option (Grid 12) := box27686_24_gram2225_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2225_run0_eq : (box27686_24_gram2224_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531)) = box27686_24_gram2225_run0 := by decide +kernel

private theorem box27686_24_gram2225_run : box27686_24_gram2224_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531) = box27686_24_gram2225_run0 :=
  box27686_24_gram2225_run0_eq

def box27686_24_gram2225 : Tree 12 := .close 5 0xa751753171a575a17531
private theorem box27686_24_gram2225_checked : box27686_24_gram2225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2224_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2225_run (by decide +kernel)

private def box27686_24_gram2226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2224_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_24_gram2226_run0 : Option (Grid 12) := box27686_24_gram2226_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2226_run0_eq : (box27686_24_gram2224_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_24_gram2226_run0 := by decide +kernel

private theorem box27686_24_gram2226_run : box27686_24_gram2224_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_24_gram2226_run0 :=
  box27686_24_gram2226_run0_eq

private def box27686_24_gram2226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2226_run0 0 0 3 7 (137477200015664) false).map Grid.toRows)
private def box27686_24_gram2226_left : Option (Grid 12) := box27686_24_gram2226_leftRows.map Grid.ofRows
private theorem box27686_24_gram2226_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2226_run0 0 0 3 7 (137477200015664) false = box27686_24_gram2226_left := by decide +kernel

private def box27686_24_gram2226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2226_run0 0 0 3 7 (137477200015664) true).map Grid.toRows)
private def box27686_24_gram2226_right : Option (Grid 12) := box27686_24_gram2226_rightRows.map Grid.ofRows
private theorem box27686_24_gram2226_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2226_run0 0 0 3 7 (137477200015664) true = box27686_24_gram2226_right := by decide +kernel

private def box27686_24_gram2227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2226_left.bind (run row27686Orientation.signs 9 0x32102130321021303210213032a7a273a371))).map Grid.toRows)
private def box27686_24_gram2227_run0 : Option (Grid 12) := box27686_24_gram2227_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2227_run0_eq : (box27686_24_gram2226_left.bind (run row27686Orientation.signs 9 0x32102130321021303210213032a7a273a371)) = box27686_24_gram2227_run0 := by decide +kernel

private theorem box27686_24_gram2227_run : box27686_24_gram2226_left.bind (run row27686Orientation.signs 9 0x32102130321021303210213032a7a273a371) = box27686_24_gram2227_run0 :=
  box27686_24_gram2227_run0_eq

private def box27686_24_gram2227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2227_run0 0 0 1 10 (140224205541154) false).map Grid.toRows)
private def box27686_24_gram2227_left : Option (Grid 12) := box27686_24_gram2227_leftRows.map Grid.ofRows
private theorem box27686_24_gram2227_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2227_run0 0 0 1 10 (140224205541154) false = box27686_24_gram2227_left := by decide +kernel

private def box27686_24_gram2227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2227_run0 0 0 1 10 (140224205541154) true).map Grid.toRows)
private def box27686_24_gram2227_right : Option (Grid 12) := box27686_24_gram2227_rightRows.map Grid.ofRows
private theorem box27686_24_gram2227_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2227_run0 0 0 1 10 (140224205541154) true = box27686_24_gram2227_right := by decide +kernel

private theorem box27686_24_gram2228_run : box27686_24_gram2227_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram2227_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram2227_left

private def box27686_24_gram2228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2227_left 0 0 1 7 (-40132149418971) false).map Grid.toRows)
private def box27686_24_gram2228_left : Option (Grid 12) := box27686_24_gram2228_leftRows.map Grid.ofRows
private theorem box27686_24_gram2228_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2227_left 0 0 1 7 (-40132149418971) false = box27686_24_gram2228_left := by decide +kernel

private def box27686_24_gram2228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2227_left 0 0 1 7 (-40132149418971) true).map Grid.toRows)
private def box27686_24_gram2228_right : Option (Grid 12) := box27686_24_gram2228_rightRows.map Grid.ofRows
private theorem box27686_24_gram2228_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2227_left 0 0 1 7 (-40132149418971) true = box27686_24_gram2228_right := by decide +kernel

private def box27686_24_gram2229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2228_left.bind (run row27686Orientation.signs 7 0x32105471213032a7504375a1a371))).map Grid.toRows)
private def box27686_24_gram2229_run0 : Option (Grid 12) := box27686_24_gram2229_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2229_run0_eq : (box27686_24_gram2228_left.bind (run row27686Orientation.signs 7 0x32105471213032a7504375a1a371)) = box27686_24_gram2229_run0 := by decide +kernel

private theorem box27686_24_gram2229_run : box27686_24_gram2228_left.bind (run row27686Orientation.signs 7 0x32105471213032a7504375a1a371) = box27686_24_gram2229_run0 :=
  box27686_24_gram2229_run0_eq

private def box27686_24_gram2229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2229_run0 0 0 3 7 (125655761355746) false).map Grid.toRows)
private def box27686_24_gram2229_left : Option (Grid 12) := box27686_24_gram2229_leftRows.map Grid.ofRows
private theorem box27686_24_gram2229_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2229_run0 0 0 3 7 (125655761355746) false = box27686_24_gram2229_left := by decide +kernel

private def box27686_24_gram2229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2229_run0 0 0 3 7 (125655761355746) true).map Grid.toRows)
private def box27686_24_gram2229_right : Option (Grid 12) := box27686_24_gram2229_rightRows.map Grid.ofRows
private theorem box27686_24_gram2229_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2229_run0 0 0 3 7 (125655761355746) true = box27686_24_gram2229_right := by decide +kernel

private def box27686_24_gram2230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2229_left.bind (run row27686Orientation.signs 32 0x61a5a67176216175762182a061a5a62161a5a62161a5a621a0737653a3726152a2715271523121306320321021303210213032104051973150316021213032a7827380739143a371537143717031))).map Grid.toRows)
private def box27686_24_gram2230_run0 : Option (Grid 12) := box27686_24_gram2230_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2230_run0_eq : (box27686_24_gram2229_left.bind (run row27686Orientation.signs 32 0x61a5a67176216175762182a061a5a62161a5a62161a5a621a0737653a3726152a2715271523121306320321021303210213032104051973150316021213032a7827380739143a371537143717031)) = box27686_24_gram2230_run0 := by decide +kernel

private def box27686_24_gram2230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2230_run0.bind (run row27686Orientation.signs 7 0x61a5a67176216175762182a061a5))).map Grid.toRows)
private def box27686_24_gram2230_run32 : Option (Grid 12) := box27686_24_gram2230_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2230_run32_eq : (box27686_24_gram2230_run0.bind (run row27686Orientation.signs 7 0x61a5a67176216175762182a061a5)) = box27686_24_gram2230_run32 := by decide +kernel

private theorem box27686_24_gram2230_run : box27686_24_gram2229_left.bind (run row27686Orientation.signs 39 0x61a5a67176216175762182a061a5a62161a5a62161a5a621a0737653a3726152a2715271523121306320321021303210213032104051973150316021213032a7827380739143a371537143717031) = box27686_24_gram2230_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x61a5a67176216175762182a061a5a62161a5a62161a5a621a0737653a3726152a2715271523121306320321021303210213032104051973150316021213032a7827380739143a371537143717031 box27686_24_gram2230_run0_eq (box27686_24_gram2230_run32_eq)

private def box27686_24_gram2230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2230_run32 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram2230_left : Option (Grid 12) := box27686_24_gram2230_leftRows.map Grid.ofRows
private theorem box27686_24_gram2230_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2230_run32 0 0 1 10 (128860601135484) false = box27686_24_gram2230_left := by decide +kernel

private def box27686_24_gram2230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2230_run32 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram2230_right : Option (Grid 12) := box27686_24_gram2230_rightRows.map Grid.ofRows
private theorem box27686_24_gram2230_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2230_run32 0 0 1 10 (128860601135484) true = box27686_24_gram2230_right := by decide +kernel

private def box27686_24_gram2231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2230_left.bind (run row27686Orientation.signs 27 0x108381a280a28261213086b996b898b661a5a67196718621762198a082a032a0a94061a5a073a671a471a371a2718261a05186217621))).map Grid.toRows)
private def box27686_24_gram2231_run0 : Option (Grid 12) := box27686_24_gram2231_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2231_run0_eq : (box27686_24_gram2230_left.bind (run row27686Orientation.signs 27 0x108381a280a28261213086b996b898b661a5a67196718621762198a082a032a0a94061a5a073a671a471a371a2718261a05186217621)) = box27686_24_gram2231_run0 := by decide +kernel

private theorem box27686_24_gram2231_run : box27686_24_gram2230_left.bind (run row27686Orientation.signs 27 0x108381a280a28261213086b996b898b661a5a67196718621762198a082a032a0a94061a5a073a671a471a371a2718261a05186217621) = box27686_24_gram2231_run0 :=
  box27686_24_gram2231_run0_eq

def box27686_24_gram2231 : Tree 12 := .close 27 0x108381a280a28261213086b996b898b661a5a67196718621762198a082a032a0a94061a5a073a671a471a371a2718261a05186217621
private theorem box27686_24_gram2231_checked : box27686_24_gram2231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2230_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2231_run (by decide +kernel)

private def box27686_24_gram2232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2230_right.bind (run row27686Orientation.signs 30 0x409884a7809798b687a386a3a472a3727032a6719671a2714271a62186217621a321632182a02130321032a721a761a542a1a671a471a371a271a051))).map Grid.toRows)
private def box27686_24_gram2232_run0 : Option (Grid 12) := box27686_24_gram2232_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2232_run0_eq : (box27686_24_gram2230_right.bind (run row27686Orientation.signs 30 0x409884a7809798b687a386a3a472a3727032a6719671a2714271a62186217621a321632182a02130321032a721a761a542a1a671a471a371a271a051)) = box27686_24_gram2232_run0 := by decide +kernel

private theorem box27686_24_gram2232_run : box27686_24_gram2230_right.bind (run row27686Orientation.signs 30 0x409884a7809798b687a386a3a472a3727032a6719671a2714271a62186217621a321632182a02130321032a721a761a542a1a671a471a371a271a051) = box27686_24_gram2232_run0 :=
  box27686_24_gram2232_run0_eq

def box27686_24_gram2232 : Tree 12 := .close 30 0x409884a7809798b687a386a3a472a3727032a6719671a2714271a62186217621a321632182a02130321032a721a761a542a1a671a471a371a271a051
private theorem box27686_24_gram2232_checked : box27686_24_gram2232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2230_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2232_run (by decide +kernel)

def box27686_24_gram2230 : Tree 12 := .split 39 0x61a5a67176216175762182a061a5a62161a5a62161a5a621a0737653a3726152a2715271523121306320321021303210213032104051973150316021213032a7827380739143a371537143717031 1 10 (128860601135484) box27686_24_gram2231 box27686_24_gram2232
private theorem box27686_24_gram2230_checked : box27686_24_gram2230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2229_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2230_run box27686_24_gram2230_left_eq box27686_24_gram2230_right_eq box27686_24_gram2231_checked box27686_24_gram2232_checked

private def box27686_24_gram2233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2229_right.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_24_gram2233_run0 : Option (Grid 12) := box27686_24_gram2233_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2233_run0_eq : (box27686_24_gram2229_right.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_24_gram2233_run0 := by decide +kernel

private theorem box27686_24_gram2233_run : box27686_24_gram2229_right.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_24_gram2233_run0 :=
  box27686_24_gram2233_run0_eq

def box27686_24_gram2233 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_24_gram2233_checked : box27686_24_gram2233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2229_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2233_run (by decide +kernel)

def box27686_24_gram2229 : Tree 12 := .split 7 0x32105471213032a7504375a1a371 3 7 (125655761355746) box27686_24_gram2230 box27686_24_gram2233
private theorem box27686_24_gram2229_checked : box27686_24_gram2229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2228_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2229_run box27686_24_gram2229_left_eq box27686_24_gram2229_right_eq box27686_24_gram2230_checked box27686_24_gram2233_checked

private def box27686_24_gram2234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2228_right.bind (run row27686Orientation.signs 12 0x312032a721a7a271a3212130321021a7a271213032a7a371))).map Grid.toRows)
private def box27686_24_gram2234_run0 : Option (Grid 12) := box27686_24_gram2234_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2234_run0_eq : (box27686_24_gram2228_right.bind (run row27686Orientation.signs 12 0x312032a721a7a271a3212130321021a7a271213032a7a371)) = box27686_24_gram2234_run0 := by decide +kernel

private theorem box27686_24_gram2234_run : box27686_24_gram2228_right.bind (run row27686Orientation.signs 12 0x312032a721a7a271a3212130321021a7a271213032a7a371) = box27686_24_gram2234_run0 :=
  box27686_24_gram2234_run0_eq

def box27686_24_gram2234 : Tree 12 := .close 12 0x312032a721a7a271a3212130321021a7a271213032a7a371
private theorem box27686_24_gram2234_checked : box27686_24_gram2234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2228_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2234_run (by decide +kernel)

def box27686_24_gram2228 : Tree 12 := .split 0 0x0 1 7 (-40132149418971) box27686_24_gram2229 box27686_24_gram2234
private theorem box27686_24_gram2228_checked : box27686_24_gram2228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2227_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2228_run box27686_24_gram2228_left_eq box27686_24_gram2228_right_eq box27686_24_gram2229_checked box27686_24_gram2234_checked

private def box27686_24_gram2235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2227_right.bind (run row27686Orientation.signs 32 0xa251a2415231a4212130321042a732a721a7a273a372a271a4515431a321432142302130321043a742a732a7a372a271405154315031a32153212130321032a7a2715271a351532150212130321032a75271a35143515341213032a775a154a1a471a351))).map Grid.toRows)
private def box27686_24_gram2235_run0 : Option (Grid 12) := box27686_24_gram2235_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2235_run0_eq : (box27686_24_gram2227_right.bind (run row27686Orientation.signs 32 0xa251a2415231a4212130321042a732a721a7a273a372a271a4515431a321432142302130321043a742a732a7a372a271405154315031a32153212130321032a7a2715271a351532150212130321032a75271a35143515341213032a775a154a1a471a351)) = box27686_24_gram2235_run0 := by decide +kernel

private def box27686_24_gram2235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2235_run0.bind (run row27686Orientation.signs 18 0xa251a2415231a4212130321042a732a721a7a273a372a271a4515431a321432142302130))).map Grid.toRows)
private def box27686_24_gram2235_run32 : Option (Grid 12) := box27686_24_gram2235_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2235_run32_eq : (box27686_24_gram2235_run0.bind (run row27686Orientation.signs 18 0xa251a2415231a4212130321042a732a721a7a273a372a271a4515431a321432142302130)) = box27686_24_gram2235_run32 := by decide +kernel

private theorem box27686_24_gram2235_run : box27686_24_gram2227_right.bind (run row27686Orientation.signs 50 0xa251a2415231a4212130321042a732a721a7a273a372a271a4515431a321432142302130321043a742a732a7a372a271405154315031a32153212130321032a7a2715271a351532150212130321032a75271a35143515341213032a775a154a1a471a351) = box27686_24_gram2235_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xa251a2415231a4212130321042a732a721a7a273a372a271a4515431a321432142302130321043a742a732a7a372a271405154315031a32153212130321032a7a2715271a351532150212130321032a75271a35143515341213032a775a154a1a471a351 box27686_24_gram2235_run0_eq (box27686_24_gram2235_run32_eq)

def box27686_24_gram2235 : Tree 12 := .close 50 0xa251a2415231a4212130321042a732a721a7a273a372a271a4515431a321432142302130321043a742a732a7a372a271405154315031a32153212130321032a7a2715271a351532150212130321032a75271a35143515341213032a775a154a1a471a351
private theorem box27686_24_gram2235_checked : box27686_24_gram2235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2227_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2235_run (by decide +kernel)

def box27686_24_gram2227 : Tree 12 := .split 9 0x32102130321021303210213032a7a273a371 1 10 (140224205541154) box27686_24_gram2228 box27686_24_gram2235
private theorem box27686_24_gram2227_checked : box27686_24_gram2227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2226_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2227_run box27686_24_gram2227_left_eq box27686_24_gram2227_right_eq box27686_24_gram2228_checked box27686_24_gram2235_checked

private def box27686_24_gram2236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2226_right.bind (run row27686Orientation.signs 6 0x71a5753171a5753171a57531))).map Grid.toRows)
private def box27686_24_gram2236_run0 : Option (Grid 12) := box27686_24_gram2236_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2236_run0_eq : (box27686_24_gram2226_right.bind (run row27686Orientation.signs 6 0x71a5753171a5753171a57531)) = box27686_24_gram2236_run0 := by decide +kernel

private theorem box27686_24_gram2236_run : box27686_24_gram2226_right.bind (run row27686Orientation.signs 6 0x71a5753171a5753171a57531) = box27686_24_gram2236_run0 :=
  box27686_24_gram2236_run0_eq

def box27686_24_gram2236 : Tree 12 := .close 6 0x71a5753171a5753171a57531
private theorem box27686_24_gram2236_checked : box27686_24_gram2236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2226_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2236_run (by decide +kernel)

def box27686_24_gram2226 : Tree 12 := .split 1 0x4371 3 7 (137477200015664) box27686_24_gram2227 box27686_24_gram2236
private theorem box27686_24_gram2226_checked : box27686_24_gram2226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2224_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2226_run box27686_24_gram2226_left_eq box27686_24_gram2226_right_eq box27686_24_gram2227_checked box27686_24_gram2236_checked

def box27686_24_gram2224 : Tree 12 := .split 0 0x0 1 7 (-53676137353483) box27686_24_gram2225 box27686_24_gram2226
private theorem box27686_24_gram2224_checked : box27686_24_gram2224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2223_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2224_run box27686_24_gram2224_left_eq box27686_24_gram2224_right_eq box27686_24_gram2225_checked box27686_24_gram2226_checked

private def box27686_24_gram2237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2223_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_24_gram2237_run0 : Option (Grid 12) := box27686_24_gram2237_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2237_run0_eq : (box27686_24_gram2223_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_24_gram2237_run0 := by decide +kernel

private theorem box27686_24_gram2237_run : box27686_24_gram2223_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_24_gram2237_run0 :=
  box27686_24_gram2237_run0_eq

def box27686_24_gram2237 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_24_gram2237_checked : box27686_24_gram2237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2223_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2237_run (by decide +kernel)

def box27686_24_gram2223 : Tree 12 := .split 0 0x0 1 10 (162951414352494) box27686_24_gram2224 box27686_24_gram2237
private theorem box27686_24_gram2223_checked : box27686_24_gram2223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2222_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2223_run box27686_24_gram2223_left_eq box27686_24_gram2223_right_eq box27686_24_gram2224_checked box27686_24_gram2237_checked

private def box27686_24_gram2238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2222_right.bind (run row27686Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27686_24_gram2238_run0 : Option (Grid 12) := box27686_24_gram2238_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2238_run0_eq : (box27686_24_gram2222_right.bind (run row27686Orientation.signs 1 0x7043)) = box27686_24_gram2238_run0 := by decide +kernel

private theorem box27686_24_gram2238_run : box27686_24_gram2222_right.bind (run row27686Orientation.signs 1 0x7043) = box27686_24_gram2238_run0 :=
  box27686_24_gram2238_run0_eq

def box27686_24_gram2238 : Tree 12 := .close 1 0x7043
private theorem box27686_24_gram2238_checked : box27686_24_gram2238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2222_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2238_run (by decide +kernel)

def box27686_24_gram2222 : Tree 12 := .split 0 0x0 3 7 (161120077335500) box27686_24_gram2223 box27686_24_gram2238
private theorem box27686_24_gram2222_checked : box27686_24_gram2222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2220_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2222_run box27686_24_gram2222_left_eq box27686_24_gram2222_right_eq box27686_24_gram2223_checked box27686_24_gram2238_checked

def box27686_24_gram2220 : Tree 12 := .split 0 0x0 1 7 (-80764113222508) box27686_24_gram2221 box27686_24_gram2222
theorem box27686_24_gram2220_checked : box27686_24_gram2220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2154_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2220_run box27686_24_gram2220_left_eq box27686_24_gram2220_right_eq box27686_24_gram2221_checked box27686_24_gram2222_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
