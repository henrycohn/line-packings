module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram2247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2221_right.bind (run row27686Orientation.signs 5 0x435150735471705175a1))).map Grid.toRows)
private def box27686_25_gram2247_run0 : Option (Grid 12) := box27686_25_gram2247_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2247_run0_eq : (box27686_25_gram2221_right.bind (run row27686Orientation.signs 5 0x435150735471705175a1)) = box27686_25_gram2247_run0 := by decide +kernel

private theorem box27686_25_gram2247_run : box27686_25_gram2221_right.bind (run row27686Orientation.signs 5 0x435150735471705175a1) = box27686_25_gram2247_run0 :=
  box27686_25_gram2247_run0_eq

private def box27686_25_gram2247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2247_run0 0 0 3 7 (102330846047587) false).map Grid.toRows)
private def box27686_25_gram2247_left : Option (Grid 12) := box27686_25_gram2247_leftRows.map Grid.ofRows
private theorem box27686_25_gram2247_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2247_run0 0 0 3 7 (102330846047587) false = box27686_25_gram2247_left := by decide +kernel

private def box27686_25_gram2247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2247_run0 0 0 3 7 (102330846047587) true).map Grid.toRows)
private def box27686_25_gram2247_right : Option (Grid 12) := box27686_25_gram2247_rightRows.map Grid.ofRows
private theorem box27686_25_gram2247_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2247_run0 0 0 3 7 (102330846047587) true = box27686_25_gram2247_right := by decide +kernel

private def box27686_25_gram2248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2247_left.bind (run row27686Orientation.signs 4 0x3270a273a3717031))).map Grid.toRows)
private def box27686_25_gram2248_run0 : Option (Grid 12) := box27686_25_gram2248_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2248_run0_eq : (box27686_25_gram2247_left.bind (run row27686Orientation.signs 4 0x3270a273a3717031)) = box27686_25_gram2248_run0 := by decide +kernel

private theorem box27686_25_gram2248_run : box27686_25_gram2247_left.bind (run row27686Orientation.signs 4 0x3270a273a3717031) = box27686_25_gram2248_run0 :=
  box27686_25_gram2248_run0_eq

private def box27686_25_gram2248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2248_run0 0 0 1 7 (-61157902896872) false).map Grid.toRows)
private def box27686_25_gram2248_left : Option (Grid 12) := box27686_25_gram2248_leftRows.map Grid.ofRows
private theorem box27686_25_gram2248_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2248_run0 0 0 1 7 (-61157902896872) false = box27686_25_gram2248_left := by decide +kernel

private def box27686_25_gram2248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2248_run0 0 0 1 7 (-61157902896872) true).map Grid.toRows)
private def box27686_25_gram2248_right : Option (Grid 12) := box27686_25_gram2248_rightRows.map Grid.ofRows
private theorem box27686_25_gram2248_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2248_run0 0 0 1 7 (-61157902896872) true = box27686_25_gram2248_right := by decide +kernel

private def box27686_25_gram2249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2248_left.bind (run row27686Orientation.signs 15 0x637232707653637253717051327032a78073507375a1a371973175317031))).map Grid.toRows)
private def box27686_25_gram2249_run0 : Option (Grid 12) := box27686_25_gram2249_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2249_run0_eq : (box27686_25_gram2248_left.bind (run row27686Orientation.signs 15 0x637232707653637253717051327032a78073507375a1a371973175317031)) = box27686_25_gram2249_run0 := by decide +kernel

private theorem box27686_25_gram2249_run : box27686_25_gram2248_left.bind (run row27686Orientation.signs 15 0x637232707653637253717051327032a78073507375a1a371973175317031) = box27686_25_gram2249_run0 :=
  box27686_25_gram2249_run0_eq

private def box27686_25_gram2249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2249_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram2249_left : Option (Grid 12) := box27686_25_gram2249_leftRows.map Grid.ofRows
private theorem box27686_25_gram2249_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2249_run0 0 0 1 10 (151885685685651) false = box27686_25_gram2249_left := by decide +kernel

private def box27686_25_gram2249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2249_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram2249_right : Option (Grid 12) := box27686_25_gram2249_rightRows.map Grid.ofRows
private theorem box27686_25_gram2249_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2249_run0 0 0 1 10 (151885685685651) true = box27686_25_gram2249_right := by decide +kernel

private def box27686_25_gram2250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2249_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862176219840213086b996b898b661a563758193a67196718621762198a084a082a032a0a940974086b961a5967584938193975395439143a6719571a271a45154314031762198a0a940213043a732a761759143a451a3514351a05154315031403176213270765363526152547153717051213043a732a7527375a1a471a351))).map Grid.toRows)
private def box27686_25_gram2250_run0 : Option (Grid 12) := box27686_25_gram2250_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2250_run0_eq : (box27686_25_gram2249_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862176219840213086b996b898b661a563758193a67196718621762198a084a082a032a0a940974086b961a5967584938193975395439143a6719571a271a45154314031762198a0a940213043a732a761759143a451a3514351a05154315031403176213270765363526152547153717051213043a732a7527375a1a471a351)) = box27686_25_gram2250_run0 := by decide +kernel

private def box27686_25_gram2250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2250_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862176219840213086b996b898b661a563758193a67196718621762198a084a082a032a0a940974086b961a5967584938193975395439143a6719571a271a451))).map Grid.toRows)
private def box27686_25_gram2250_run32 : Option (Grid 12) := box27686_25_gram2250_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2250_run32_eq : (box27686_25_gram2250_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862176219840213086b996b898b661a563758193a67196718621762198a084a082a032a0a940974086b961a5967584938193975395439143a6719571a271a451)) = box27686_25_gram2250_run32 := by decide +kernel

private def box27686_25_gram2250_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2250_run32.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69671))).map Grid.toRows)
private def box27686_25_gram2250_run64 : Option (Grid 12) := box27686_25_gram2250_run64Rows.map Grid.ofRows
private theorem box27686_25_gram2250_run64_eq : (box27686_25_gram2250_run32.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69671)) = box27686_25_gram2250_run64 := by decide +kernel

private theorem box27686_25_gram2250_run : box27686_25_gram2249_left.bind (run row27686Orientation.signs 69 0x63b996b8b39898b69671862176219840213086b996b898b661a563758193a67196718621762198a084a082a032a0a940974086b961a5967584938193975395439143a6719571a271a45154314031762198a0a940213043a732a761759143a451a3514351a05154315031403176213270765363526152547153717051213043a732a7527375a1a471a351) = box27686_25_gram2250_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x63b996b8b39898b69671862176219840213086b996b898b661a563758193a67196718621762198a084a082a032a0a940974086b961a5967584938193975395439143a6719571a271a45154314031762198a0a940213043a732a761759143a451a3514351a05154315031403176213270765363526152547153717051213043a732a7527375a1a471a351 box27686_25_gram2250_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x63b996b8b39898b69671862176219840213086b996b898b661a563758193a67196718621762198a084a082a032a0a940974086b961a5967584938193975395439143a6719571a271a451 box27686_25_gram2250_run32_eq (box27686_25_gram2250_run64_eq))

def box27686_25_gram2250 : Tree 12 := .close 69 0x63b996b8b39898b69671862176219840213086b996b898b661a563758193a67196718621762198a084a082a032a0a940974086b961a5967584938193975395439143a6719571a271a45154314031762198a0a940213043a732a761759143a451a3514351a05154315031403176213270765363526152547153717051213043a732a7527375a1a471a351
private theorem box27686_25_gram2250_checked : box27686_25_gram2250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2249_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2250_run (by decide +kernel)

private def box27686_25_gram2251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2249_right.bind (run row27686Orientation.signs 3 0x71a5753171a5))).map Grid.toRows)
private def box27686_25_gram2251_run0 : Option (Grid 12) := box27686_25_gram2251_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2251_run0_eq : (box27686_25_gram2249_right.bind (run row27686Orientation.signs 3 0x71a5753171a5)) = box27686_25_gram2251_run0 := by decide +kernel

private theorem box27686_25_gram2251_run : box27686_25_gram2249_right.bind (run row27686Orientation.signs 3 0x71a5753171a5) = box27686_25_gram2251_run0 :=
  box27686_25_gram2251_run0_eq

def box27686_25_gram2251 : Tree 12 := .close 3 0x71a5753171a5
private theorem box27686_25_gram2251_checked : box27686_25_gram2251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2249_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2251_run (by decide +kernel)

def box27686_25_gram2249 : Tree 12 := .split 15 0x637232707653637253717051327032a78073507375a1a371973175317031 1 10 (151885685685651) box27686_25_gram2250 box27686_25_gram2251
private theorem box27686_25_gram2249_checked : box27686_25_gram2249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2248_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2249_run box27686_25_gram2249_left_eq box27686_25_gram2249_right_eq box27686_25_gram2250_checked box27686_25_gram2251_checked

private def box27686_25_gram2252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2248_right.bind (run row27686Orientation.signs 12 0x632021304231503140313270213032a7a371537143717031))).map Grid.toRows)
private def box27686_25_gram2252_run0 : Option (Grid 12) := box27686_25_gram2252_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2252_run0_eq : (box27686_25_gram2248_right.bind (run row27686Orientation.signs 12 0x632021304231503140313270213032a7a371537143717031)) = box27686_25_gram2252_run0 := by decide +kernel

private theorem box27686_25_gram2252_run : box27686_25_gram2248_right.bind (run row27686Orientation.signs 12 0x632021304231503140313270213032a7a371537143717031) = box27686_25_gram2252_run0 :=
  box27686_25_gram2252_run0_eq

private def box27686_25_gram2252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2252_run0 0 0 1 10 (151885685685651) false).map Grid.toRows)
private def box27686_25_gram2252_left : Option (Grid 12) := box27686_25_gram2252_leftRows.map Grid.ofRows
private theorem box27686_25_gram2252_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2252_run0 0 0 1 10 (151885685685651) false = box27686_25_gram2252_left := by decide +kernel

private def box27686_25_gram2252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2252_run0 0 0 1 10 (151885685685651) true).map Grid.toRows)
private def box27686_25_gram2252_right : Option (Grid 12) := box27686_25_gram2252_rightRows.map Grid.ofRows
private theorem box27686_25_gram2252_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2252_run0 0 0 1 10 (151885685685651) true = box27686_25_gram2252_right := by decide +kernel

private def box27686_25_gram2253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2252_left.bind (run row27686Orientation.signs 32 0x84a721a761a587a380a3a372a671a27176212130321021a761a5a2712130321021a7a671a27176212130321021a761a5a671a2712130321021a7a2712130321021a761a5a271a62176212130321021a761a5a27121a7a271a621213021a761a5a271a6213270213021a7975370a26472a2714271a05150313270213021a761a55371a271705132a021a787a175a1a471a271a051))).map Grid.toRows)
private def box27686_25_gram2253_run0 : Option (Grid 12) := box27686_25_gram2253_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2253_run0_eq : (box27686_25_gram2252_left.bind (run row27686Orientation.signs 32 0x84a721a761a587a380a3a372a671a27176212130321021a761a5a2712130321021a7a671a27176212130321021a761a5a671a2712130321021a7a2712130321021a761a5a271a62176212130321021a761a5a27121a7a271a621213021a761a5a271a6213270213021a7975370a26472a2714271a05150313270213021a761a55371a271705132a021a787a175a1a471a271a051)) = box27686_25_gram2253_run0 := by decide +kernel

private def box27686_25_gram2253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2253_run0.bind (run row27686Orientation.signs 32 0x84a721a761a587a380a3a372a671a27176212130321021a761a5a2712130321021a7a671a27176212130321021a761a5a671a2712130321021a7a2712130321021a761a5a271a62176212130321021a761a5a271))).map Grid.toRows)
private def box27686_25_gram2253_run32 : Option (Grid 12) := box27686_25_gram2253_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2253_run32_eq : (box27686_25_gram2253_run0.bind (run row27686Orientation.signs 32 0x84a721a761a587a380a3a372a671a27176212130321021a761a5a2712130321021a7a671a27176212130321021a761a5a671a2712130321021a7a2712130321021a761a5a271a62176212130321021a761a5a271)) = box27686_25_gram2253_run32 := by decide +kernel

private def box27686_25_gram2253_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2253_run32.bind (run row27686Orientation.signs 10 0x84a721a761a587a380a3a372a671a27176212130))).map Grid.toRows)
private def box27686_25_gram2253_run64 : Option (Grid 12) := box27686_25_gram2253_run64Rows.map Grid.ofRows
private theorem box27686_25_gram2253_run64_eq : (box27686_25_gram2253_run32.bind (run row27686Orientation.signs 10 0x84a721a761a587a380a3a372a671a27176212130)) = box27686_25_gram2253_run64 := by decide +kernel

private theorem box27686_25_gram2253_run : box27686_25_gram2252_left.bind (run row27686Orientation.signs 74 0x84a721a761a587a380a3a372a671a27176212130321021a761a5a2712130321021a7a671a27176212130321021a761a5a671a2712130321021a7a2712130321021a761a5a271a62176212130321021a761a5a27121a7a271a621213021a761a5a271a6213270213021a7975370a26472a2714271a05150313270213021a761a55371a271705132a021a787a175a1a471a271a051) = box27686_25_gram2253_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x84a721a761a587a380a3a372a671a27176212130321021a761a5a2712130321021a7a671a27176212130321021a761a5a671a2712130321021a7a2712130321021a761a5a271a62176212130321021a761a5a27121a7a271a621213021a761a5a271a6213270213021a7975370a26472a2714271a05150313270213021a761a55371a271705132a021a787a175a1a471a271a051 box27686_25_gram2253_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x84a721a761a587a380a3a372a671a27176212130321021a761a5a2712130321021a7a671a27176212130321021a761a5a671a2712130321021a7a2712130321021a761a5a271a62176212130321021a761a5a271 box27686_25_gram2253_run32_eq (box27686_25_gram2253_run64_eq))

private def box27686_25_gram2253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2253_run64 0 0 3 7 (96427529165306) false).map Grid.toRows)
private def box27686_25_gram2253_left : Option (Grid 12) := box27686_25_gram2253_leftRows.map Grid.ofRows
private theorem box27686_25_gram2253_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2253_run64 0 0 3 7 (96427529165306) false = box27686_25_gram2253_left := by decide +kernel

private def box27686_25_gram2253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2253_run64 0 0 3 7 (96427529165306) true).map Grid.toRows)
private def box27686_25_gram2253_right : Option (Grid 12) := box27686_25_gram2253_rightRows.map Grid.ofRows
private theorem box27686_25_gram2253_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2253_run64 0 0 3 7 (96427529165306) true = box27686_25_gram2253_right := by decide +kernel

private def box27686_25_gram2254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2253_left.bind (run row27686Orientation.signs 32 0xa87687a386a376a3a683a6738673a382a37287326371a2718261762163212130321086b996b832a721a798b661a587a382a38673a27382739643a372a67196716471a3716371437176216321984021303210))).map Grid.toRows)
private def box27686_25_gram2254_run0 : Option (Grid 12) := box27686_25_gram2254_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2254_run0_eq : (box27686_25_gram2253_left.bind (run row27686Orientation.signs 32 0xa87687a386a376a3a683a6738673a382a37287326371a2718261762163212130321086b996b832a721a798b661a587a382a38673a27382739643a372a67196716471a3716371437176216321984021303210)) = box27686_25_gram2254_run0 := by decide +kernel

private def box27686_25_gram2254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2254_run0.bind (run row27686Orientation.signs 9 0xa87687a386a376a3a683a6738673a382a372))).map Grid.toRows)
private def box27686_25_gram2254_run32 : Option (Grid 12) := box27686_25_gram2254_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2254_run32_eq : (box27686_25_gram2254_run0.bind (run row27686Orientation.signs 9 0xa87687a386a376a3a683a6738673a382a372)) = box27686_25_gram2254_run32 := by decide +kernel

private theorem box27686_25_gram2254_run : box27686_25_gram2253_left.bind (run row27686Orientation.signs 41 0xa87687a386a376a3a683a6738673a382a37287326371a2718261762163212130321086b996b832a721a798b661a587a382a38673a27382739643a372a67196716471a3716371437176216321984021303210) = box27686_25_gram2254_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa87687a386a376a3a683a6738673a382a37287326371a2718261762163212130321086b996b832a721a798b661a587a382a38673a27382739643a372a67196716471a3716371437176216321984021303210 box27686_25_gram2254_run0_eq (box27686_25_gram2254_run32_eq)

def box27686_25_gram2254 : Tree 12 := .close 41 0xa87687a386a376a3a683a6738673a382a37287326371a2718261762163212130321086b996b832a721a798b661a587a382a38673a27382739643a372a67196716471a3716371437176216321984021303210
private theorem box27686_25_gram2254_checked : box27686_25_gram2254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2253_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2254_run (by decide +kernel)

private def box27686_25_gram2255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2253_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a372a371))).map Grid.toRows)
private def box27686_25_gram2255_run0 : Option (Grid 12) := box27686_25_gram2255_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2255_run0_eq : (box27686_25_gram2253_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a372a371)) = box27686_25_gram2255_run0 := by decide +kernel

private theorem box27686_25_gram2255_run : box27686_25_gram2253_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a372a371) = box27686_25_gram2255_run0 :=
  box27686_25_gram2255_run0_eq

def box27686_25_gram2255 : Tree 12 := .close 6 0x312032a721a7a273a372a371
private theorem box27686_25_gram2255_checked : box27686_25_gram2255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2253_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2255_run (by decide +kernel)

def box27686_25_gram2253 : Tree 12 := .split 74 0x84a721a761a587a380a3a372a671a27176212130321021a761a5a2712130321021a7a671a27176212130321021a761a5a671a2712130321021a7a2712130321021a761a5a271a62176212130321021a761a5a27121a7a271a621213021a761a5a271a6213270213021a7975370a26472a2714271a05150313270213021a761a55371a271705132a021a787a175a1a471a271a051 3 7 (96427529165306) box27686_25_gram2254 box27686_25_gram2255
private theorem box27686_25_gram2253_checked : box27686_25_gram2253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2252_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2253_run box27686_25_gram2253_left_eq box27686_25_gram2253_right_eq box27686_25_gram2254_checked box27686_25_gram2255_checked

private def box27686_25_gram2256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2252_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271))).map Grid.toRows)
private def box27686_25_gram2256_run0 : Option (Grid 12) := box27686_25_gram2256_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2256_run0_eq : (box27686_25_gram2252_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271)) = box27686_25_gram2256_run0 := by decide +kernel

private theorem box27686_25_gram2256_run : box27686_25_gram2252_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271) = box27686_25_gram2256_run0 :=
  box27686_25_gram2256_run0_eq

def box27686_25_gram2256 : Tree 12 := .close 5 0x312032a721a7a371a271
private theorem box27686_25_gram2256_checked : box27686_25_gram2256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2252_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2256_run (by decide +kernel)

def box27686_25_gram2252 : Tree 12 := .split 12 0x632021304231503140313270213032a7a371537143717031 1 10 (151885685685651) box27686_25_gram2253 box27686_25_gram2256
private theorem box27686_25_gram2252_checked : box27686_25_gram2252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2248_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2252_run box27686_25_gram2252_left_eq box27686_25_gram2252_right_eq box27686_25_gram2253_checked box27686_25_gram2256_checked

def box27686_25_gram2248 : Tree 12 := .split 4 0x3270a273a3717031 1 7 (-61157902896872) box27686_25_gram2249 box27686_25_gram2252
private theorem box27686_25_gram2248_checked : box27686_25_gram2248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2247_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2248_run box27686_25_gram2248_left_eq box27686_25_gram2248_right_eq box27686_25_gram2249_checked box27686_25_gram2252_checked

private def box27686_25_gram2257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2247_right.bind (run row27686Orientation.signs 14 0x32104231213032102130321032a7a351213032a7a273a37153714371))).map Grid.toRows)
private def box27686_25_gram2257_run0 : Option (Grid 12) := box27686_25_gram2257_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2257_run0_eq : (box27686_25_gram2247_right.bind (run row27686Orientation.signs 14 0x32104231213032102130321032a7a351213032a7a273a37153714371)) = box27686_25_gram2257_run0 := by decide +kernel

private theorem box27686_25_gram2257_run : box27686_25_gram2247_right.bind (run row27686Orientation.signs 14 0x32104231213032102130321032a7a351213032a7a273a37153714371) = box27686_25_gram2257_run0 :=
  box27686_25_gram2257_run0_eq

private def box27686_25_gram2257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2257_run0 0 0 1 7 (-61157902896872) false).map Grid.toRows)
private def box27686_25_gram2257_left : Option (Grid 12) := box27686_25_gram2257_leftRows.map Grid.ofRows
private theorem box27686_25_gram2257_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2257_run0 0 0 1 7 (-61157902896872) false = box27686_25_gram2257_left := by decide +kernel

private def box27686_25_gram2257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2257_run0 0 0 1 7 (-61157902896872) true).map Grid.toRows)
private def box27686_25_gram2257_right : Option (Grid 12) := box27686_25_gram2257_rightRows.map Grid.ofRows
private theorem box27686_25_gram2257_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2257_run0 0 0 1 7 (-61157902896872) true = box27686_25_gram2257_right := by decide +kernel

private def box27686_25_gram2258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2257_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_25_gram2258_run0 : Option (Grid 12) := box27686_25_gram2258_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2258_run0_eq : (box27686_25_gram2257_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_25_gram2258_run0 := by decide +kernel

private theorem box27686_25_gram2258_run : box27686_25_gram2257_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_25_gram2258_run0 :=
  box27686_25_gram2258_run0_eq

def box27686_25_gram2258 : Tree 12 := .close 2 0xa7517531
private theorem box27686_25_gram2258_checked : box27686_25_gram2258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2257_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2258_run (by decide +kernel)

private def box27686_25_gram2259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2257_right.bind (run row27686Orientation.signs 32 0x86b996b898b686a3a6738673a653a372a27196317621a321632198402130321084a721a761a587a380a3a073a472a3727032a671a271427176212130321042a721a761a5a271a621213021a76152a27152715231327021303210a072703232717051503140312130632032a7914375a1a471a3714371))).map Grid.toRows)
private def box27686_25_gram2259_run0 : Option (Grid 12) := box27686_25_gram2259_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2259_run0_eq : (box27686_25_gram2257_right.bind (run row27686Orientation.signs 32 0x86b996b898b686a3a6738673a653a372a27196317621a321632198402130321084a721a761a587a380a3a073a472a3727032a671a271427176212130321042a721a761a5a271a621213021a76152a27152715231327021303210a072703232717051503140312130632032a7914375a1a471a3714371)) = box27686_25_gram2259_run0 := by decide +kernel

private def box27686_25_gram2259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2259_run0.bind (run row27686Orientation.signs 27 0x86b996b898b686a3a6738673a653a372a27196317621a321632198402130321084a721a761a587a380a3a073a472a3727032a671a271))).map Grid.toRows)
private def box27686_25_gram2259_run32 : Option (Grid 12) := box27686_25_gram2259_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2259_run32_eq : (box27686_25_gram2259_run0.bind (run row27686Orientation.signs 27 0x86b996b898b686a3a6738673a653a372a27196317621a321632198402130321084a721a761a587a380a3a073a472a3727032a671a271)) = box27686_25_gram2259_run32 := by decide +kernel

private theorem box27686_25_gram2259_run : box27686_25_gram2257_right.bind (run row27686Orientation.signs 59 0x86b996b898b686a3a6738673a653a372a27196317621a321632198402130321084a721a761a587a380a3a073a472a3727032a671a271427176212130321042a721a761a5a271a621213021a76152a27152715231327021303210a072703232717051503140312130632032a7914375a1a471a3714371) = box27686_25_gram2259_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x86b996b898b686a3a6738673a653a372a27196317621a321632198402130321084a721a761a587a380a3a073a472a3727032a671a271427176212130321042a721a761a5a271a621213021a76152a27152715231327021303210a072703232717051503140312130632032a7914375a1a471a3714371 box27686_25_gram2259_run0_eq (box27686_25_gram2259_run32_eq)

def box27686_25_gram2259 : Tree 12 := .close 59 0x86b996b898b686a3a6738673a653a372a27196317621a321632198402130321084a721a761a587a380a3a073a472a3727032a671a271427176212130321042a721a761a5a271a621213021a76152a27152715231327021303210a072703232717051503140312130632032a7914375a1a471a3714371
private theorem box27686_25_gram2259_checked : box27686_25_gram2259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2257_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2259_run (by decide +kernel)

def box27686_25_gram2257 : Tree 12 := .split 14 0x32104231213032102130321032a7a351213032a7a273a37153714371 1 7 (-61157902896872) box27686_25_gram2258 box27686_25_gram2259
private theorem box27686_25_gram2257_checked : box27686_25_gram2257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2247_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2257_run box27686_25_gram2257_left_eq box27686_25_gram2257_right_eq box27686_25_gram2258_checked box27686_25_gram2259_checked

def box27686_25_gram2247 : Tree 12 := .split 5 0x435150735471705175a1 3 7 (102330846047587) box27686_25_gram2248 box27686_25_gram2257
theorem box27686_25_gram2247_checked : box27686_25_gram2247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2221_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2247_run box27686_25_gram2247_left_eq box27686_25_gram2247_right_eq box27686_25_gram2248_checked box27686_25_gram2257_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
