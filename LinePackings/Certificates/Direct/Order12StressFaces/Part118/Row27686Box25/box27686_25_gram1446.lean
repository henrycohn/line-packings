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
private def box27686_25_gram1446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1445_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_25_gram1446_run0 : Option (Grid 12) := box27686_25_gram1446_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1446_run0_eq : (box27686_25_gram1445_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_25_gram1446_run0 := by decide +kernel

private theorem box27686_25_gram1446_run : box27686_25_gram1445_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_25_gram1446_run0 :=
  box27686_25_gram1446_run0_eq

private def box27686_25_gram1446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1446_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram1446_left : Option (Grid 12) := box27686_25_gram1446_leftRows.map Grid.ofRows
private theorem box27686_25_gram1446_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1446_run0 0 0 1 10 (106521794291261) false = box27686_25_gram1446_left := by decide +kernel

private def box27686_25_gram1446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1446_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram1446_right : Option (Grid 12) := box27686_25_gram1446_rightRows.map Grid.ofRows
private theorem box27686_25_gram1446_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1446_run0 0 0 1 10 (106521794291261) true = box27686_25_gram1446_right := by decide +kernel

private def box27686_25_gram1447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1446_left.bind (run row27686Orientation.signs 32 0x819481939183817387a184719841849091748193978371838173807387a140818471873171949174819397839173817387a191749783817387a1819391749783817387a187318193917384a09174978384909830807387a187a3a073a471a371))).map Grid.toRows)
private def box27686_25_gram1447_run0 : Option (Grid 12) := box27686_25_gram1447_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1447_run0_eq : (box27686_25_gram1446_left.bind (run row27686Orientation.signs 32 0x819481939183817387a184719841849091748193978371838173807387a140818471873171949174819397839173817387a191749783817387a1819391749783817387a187318193917384a09174978384909830807387a187a3a073a471a371)) = box27686_25_gram1447_run0 := by decide +kernel

private def box27686_25_gram1447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1447_run0.bind (run row27686Orientation.signs 16 0x819481939183817387a184719841849091748193978371838173807387a14081))).map Grid.toRows)
private def box27686_25_gram1447_run32 : Option (Grid 12) := box27686_25_gram1447_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1447_run32_eq : (box27686_25_gram1447_run0.bind (run row27686Orientation.signs 16 0x819481939183817387a184719841849091748193978371838173807387a14081)) = box27686_25_gram1447_run32 := by decide +kernel

private theorem box27686_25_gram1447_run : box27686_25_gram1446_left.bind (run row27686Orientation.signs 48 0x819481939183817387a184719841849091748193978371838173807387a140818471873171949174819397839173817387a191749783817387a1819391749783817387a187318193917384a09174978384909830807387a187a3a073a471a371) = box27686_25_gram1447_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x819481939183817387a184719841849091748193978371838173807387a140818471873171949174819397839173817387a191749783817387a1819391749783817387a187318193917384a09174978384909830807387a187a3a073a471a371 box27686_25_gram1447_run0_eq (box27686_25_gram1447_run32_eq)

def box27686_25_gram1447 : Tree 12 := .close 48 0x819481939183817387a184719841849091748193978371838173807387a140818471873171949174819397839173817387a191749783817387a1819391749783817387a187318193917384a09174978384909830807387a187a3a073a471a371
private theorem box27686_25_gram1447_checked : box27686_25_gram1447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1446_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1447_run (by decide +kernel)

private def box27686_25_gram1448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1446_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_25_gram1448_run0 : Option (Grid 12) := box27686_25_gram1448_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1448_run0_eq : (box27686_25_gram1446_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_25_gram1448_run0 := by decide +kernel

private theorem box27686_25_gram1448_run : box27686_25_gram1446_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_25_gram1448_run0 :=
  box27686_25_gram1448_run0_eq

private def box27686_25_gram1448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1448_run0 0 0 1 7 (-61157902896872) false).map Grid.toRows)
private def box27686_25_gram1448_left : Option (Grid 12) := box27686_25_gram1448_leftRows.map Grid.ofRows
private theorem box27686_25_gram1448_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1448_run0 0 0 1 7 (-61157902896872) false = box27686_25_gram1448_left := by decide +kernel

private def box27686_25_gram1448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1448_run0 0 0 1 7 (-61157902896872) true).map Grid.toRows)
private def box27686_25_gram1448_right : Option (Grid 12) := box27686_25_gram1448_rightRows.map Grid.ofRows
private theorem box27686_25_gram1448_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1448_run0 0 0 1 7 (-61157902896872) true = box27686_25_gram1448_right := by decide +kernel

private def box27686_25_gram1449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1448_left.bind (run row27686Orientation.signs 13 0xa05132709830807387a1705187a3a273507375a1a471a3717031))).map Grid.toRows)
private def box27686_25_gram1449_run0 : Option (Grid 12) := box27686_25_gram1449_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1449_run0_eq : (box27686_25_gram1448_left.bind (run row27686Orientation.signs 13 0xa05132709830807387a1705187a3a273507375a1a471a3717031)) = box27686_25_gram1449_run0 := by decide +kernel

private theorem box27686_25_gram1449_run : box27686_25_gram1448_left.bind (run row27686Orientation.signs 13 0xa05132709830807387a1705187a3a273507375a1a471a3717031) = box27686_25_gram1449_run0 :=
  box27686_25_gram1449_run0_eq

private def box27686_25_gram1449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1449_run0 0 0 3 7 (96427529165306) false).map Grid.toRows)
private def box27686_25_gram1449_left : Option (Grid 12) := box27686_25_gram1449_leftRows.map Grid.ofRows
private theorem box27686_25_gram1449_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1449_run0 0 0 3 7 (96427529165306) false = box27686_25_gram1449_left := by decide +kernel

private def box27686_25_gram1449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1449_run0 0 0 3 7 (96427529165306) true).map Grid.toRows)
private def box27686_25_gram1449_right : Option (Grid 12) := box27686_25_gram1449_rightRows.map Grid.ofRows
private theorem box27686_25_gram1449_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1449_run0 0 0 3 7 (96427529165306) true = box27686_25_gram1449_right := by decide +kernel

private def box27686_25_gram1450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1449_left.bind (run row27686Orientation.signs 13 0x9174978391839173817387a181939174978387a1819391434371))).map Grid.toRows)
private def box27686_25_gram1450_run0 : Option (Grid 12) := box27686_25_gram1450_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1450_run0_eq : (box27686_25_gram1449_left.bind (run row27686Orientation.signs 13 0x9174978391839173817387a181939174978387a1819391434371)) = box27686_25_gram1450_run0 := by decide +kernel

private theorem box27686_25_gram1450_run : box27686_25_gram1449_left.bind (run row27686Orientation.signs 13 0x9174978391839173817387a181939174978387a1819391434371) = box27686_25_gram1450_run0 :=
  box27686_25_gram1450_run0_eq

def box27686_25_gram1450 : Tree 12 := .close 13 0x9174978391839173817387a181939174978387a1819391434371
private theorem box27686_25_gram1450_checked : box27686_25_gram1450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1449_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1450_run (by decide +kernel)

private def box27686_25_gram1451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1449_right.bind (run row27686Orientation.signs 32 0x98b69675957197318621762182a0984096b861a5917497838273917381738073765387a18731a621862184a082a0984081936372615252a1a271403184a0213091748493978352739173a07380735371437132717031))).map Grid.toRows)
private def box27686_25_gram1451_run0 : Option (Grid 12) := box27686_25_gram1451_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1451_run0_eq : (box27686_25_gram1449_right.bind (run row27686Orientation.signs 32 0x98b69675957197318621762182a0984096b861a5917497838273917381738073765387a18731a621862184a082a0984081936372615252a1a271403184a0213091748493978352739173a07380735371437132717031)) = box27686_25_gram1451_run0 := by decide +kernel

private def box27686_25_gram1451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1451_run0.bind (run row27686Orientation.signs 11 0x98b69675957197318621762182a0984096b861a59174))).map Grid.toRows)
private def box27686_25_gram1451_run32 : Option (Grid 12) := box27686_25_gram1451_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1451_run32_eq : (box27686_25_gram1451_run0.bind (run row27686Orientation.signs 11 0x98b69675957197318621762182a0984096b861a59174)) = box27686_25_gram1451_run32 := by decide +kernel

private theorem box27686_25_gram1451_run : box27686_25_gram1449_right.bind (run row27686Orientation.signs 43 0x98b69675957197318621762182a0984096b861a5917497838273917381738073765387a18731a621862184a082a0984081936372615252a1a271403184a0213091748493978352739173a07380735371437132717031) = box27686_25_gram1451_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b69675957197318621762182a0984096b861a5917497838273917381738073765387a18731a621862184a082a0984081936372615252a1a271403184a0213091748493978352739173a07380735371437132717031 box27686_25_gram1451_run0_eq (box27686_25_gram1451_run32_eq)

def box27686_25_gram1451 : Tree 12 := .close 43 0x98b69675957197318621762182a0984096b861a5917497838273917381738073765387a18731a621862184a082a0984081936372615252a1a271403184a0213091748493978352739173a07380735371437132717031
private theorem box27686_25_gram1451_checked : box27686_25_gram1451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1449_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1451_run (by decide +kernel)

def box27686_25_gram1449 : Tree 12 := .split 13 0xa05132709830807387a1705187a3a273507375a1a471a3717031 3 7 (96427529165306) box27686_25_gram1450 box27686_25_gram1451
private theorem box27686_25_gram1449_checked : box27686_25_gram1449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1448_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1449_run box27686_25_gram1449_left_eq box27686_25_gram1449_right_eq box27686_25_gram1450_checked box27686_25_gram1451_checked

private def box27686_25_gram1452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1448_right.bind (run row27686Orientation.signs 10 0xa0519830807387a187a3507375a1a471a3717031))).map Grid.toRows)
private def box27686_25_gram1452_run0 : Option (Grid 12) := box27686_25_gram1452_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1452_run0_eq : (box27686_25_gram1448_right.bind (run row27686Orientation.signs 10 0xa0519830807387a187a3507375a1a471a3717031)) = box27686_25_gram1452_run0 := by decide +kernel

private theorem box27686_25_gram1452_run : box27686_25_gram1448_right.bind (run row27686Orientation.signs 10 0xa0519830807387a187a3507375a1a471a3717031) = box27686_25_gram1452_run0 :=
  box27686_25_gram1452_run0_eq

private def box27686_25_gram1452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1452_run0 0 0 3 7 (96427529165306) false).map Grid.toRows)
private def box27686_25_gram1452_left : Option (Grid 12) := box27686_25_gram1452_leftRows.map Grid.ofRows
private theorem box27686_25_gram1452_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1452_run0 0 0 3 7 (96427529165306) false = box27686_25_gram1452_left := by decide +kernel

private def box27686_25_gram1452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1452_run0 0 0 3 7 (96427529165306) true).map Grid.toRows)
private def box27686_25_gram1452_right : Option (Grid 12) := box27686_25_gram1452_rightRows.map Grid.ofRows
private theorem box27686_25_gram1452_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1452_run0 0 0 3 7 (96427529165306) true = box27686_25_gram1452_right := by decide +kernel

private def box27686_25_gram1453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1452_left.bind (run row27686Orientation.signs 24 0xb793b183b398984084a0978380737653637287a1819398439143403184a0327043a78493a0738073a371537143717031))).map Grid.toRows)
private def box27686_25_gram1453_run0 : Option (Grid 12) := box27686_25_gram1453_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1453_run0_eq : (box27686_25_gram1452_left.bind (run row27686Orientation.signs 24 0xb793b183b398984084a0978380737653637287a1819398439143403184a0327043a78493a0738073a371537143717031)) = box27686_25_gram1453_run0 := by decide +kernel

private theorem box27686_25_gram1453_run : box27686_25_gram1452_left.bind (run row27686Orientation.signs 24 0xb793b183b398984084a0978380737653637287a1819398439143403184a0327043a78493a0738073a371537143717031) = box27686_25_gram1453_run0 :=
  box27686_25_gram1453_run0_eq

private def box27686_25_gram1453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1453_run0 0 0 1 7 (-55487416472573) false).map Grid.toRows)
private def box27686_25_gram1453_left : Option (Grid 12) := box27686_25_gram1453_leftRows.map Grid.ofRows
private theorem box27686_25_gram1453_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1453_run0 0 0 1 7 (-55487416472573) false = box27686_25_gram1453_left := by decide +kernel

private def box27686_25_gram1453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1453_run0 0 0 1 7 (-55487416472573) true).map Grid.toRows)
private def box27686_25_gram1453_right : Option (Grid 12) := box27686_25_gram1453_rightRows.map Grid.ofRows
private theorem box27686_25_gram1453_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1453_run0 0 0 1 7 (-55487416472573) true = box27686_25_gram1453_right := by decide +kernel

private def box27686_25_gram1454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1453_left.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b8967586756175957496a397838673857321738073984363526152763287a185a1957185715471974184a03270a940a6758193a98352732173a0738073765391439043637275a1a471a37163715371437132717031))).map Grid.toRows)
private def box27686_25_gram1454_run0 : Option (Grid 12) := box27686_25_gram1454_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1454_run0_eq : (box27686_25_gram1453_left.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b8967586756175957496a397838673857321738073984363526152763287a185a1957185715471974184a03270a940a6758193a98352732173a0738073765391439043637275a1a471a37163715371437132717031)) = box27686_25_gram1454_run0 := by decide +kernel

private def box27686_25_gram1454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1454_run0.bind (run row27686Orientation.signs 16 0x76217680618086b960a996b8967586756175957496a397838673857321738073))).map Grid.toRows)
private def box27686_25_gram1454_run32 : Option (Grid 12) := box27686_25_gram1454_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1454_run32_eq : (box27686_25_gram1454_run0.bind (run row27686Orientation.signs 16 0x76217680618086b960a996b8967586756175957496a397838673857321738073)) = box27686_25_gram1454_run32 := by decide +kernel

private theorem box27686_25_gram1454_run : box27686_25_gram1453_left.bind (run row27686Orientation.signs 48 0x76217680618086b960a996b8967586756175957496a397838673857321738073984363526152763287a185a1957185715471974184a03270a940a6758193a98352732173a0738073765391439043637275a1a471a37163715371437132717031) = box27686_25_gram1454_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x76217680618086b960a996b8967586756175957496a397838673857321738073984363526152763287a185a1957185715471974184a03270a940a6758193a98352732173a0738073765391439043637275a1a471a37163715371437132717031 box27686_25_gram1454_run0_eq (box27686_25_gram1454_run32_eq)

def box27686_25_gram1454 : Tree 12 := .close 48 0x76217680618086b960a996b8967586756175957496a397838673857321738073984363526152763287a185a1957185715471974184a03270a940a6758193a98352732173a0738073765391439043637275a1a471a37163715371437132717031
private theorem box27686_25_gram1454_checked : box27686_25_gram1454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1453_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1454_run (by decide +kernel)

private def box27686_25_gram1455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1453_right.bind (run row27686Orientation.signs 32 0x21b8b19782b621b6b1768675b1756175b2659174b753b792b562b28185718621762192a0b398b198b597b1979783a2738273527381732173984391439043b79276929672615287a1b7819571954197318731403184a092a082a032a021a03270a94043a7b18487a384938193a983a2735273a07391439043a07275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_25_gram1455_run0 : Option (Grid 12) := box27686_25_gram1455_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1455_run0_eq : (box27686_25_gram1453_right.bind (run row27686Orientation.signs 32 0x21b8b19782b621b6b1768675b1756175b2659174b753b792b562b28185718621762192a0b398b198b597b1979783a2738273527381732173984391439043b79276929672615287a1b7819571954197318731403184a092a082a032a021a03270a94043a7b18487a384938193a983a2735273a07391439043a07275a1a4715471a371537143717031)) = box27686_25_gram1455_run0 := by decide +kernel

private def box27686_25_gram1455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1455_run0.bind (run row27686Orientation.signs 32 0x21b8b19782b621b6b1768675b1756175b2659174b753b792b562b28185718621762192a0b398b198b597b1979783a2738273527381732173984391439043b79276929672615287a1))).map Grid.toRows)
private def box27686_25_gram1455_run32 : Option (Grid 12) := box27686_25_gram1455_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1455_run32_eq : (box27686_25_gram1455_run0.bind (run row27686Orientation.signs 32 0x21b8b19782b621b6b1768675b1756175b2659174b753b792b562b28185718621762192a0b398b198b597b1979783a2738273527381732173984391439043b79276929672615287a1)) = box27686_25_gram1455_run32 := by decide +kernel

private def box27686_25_gram1455_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1455_run32.bind (run row27686Orientation.signs 4 0x21b8b19782b621b6))).map Grid.toRows)
private def box27686_25_gram1455_run64 : Option (Grid 12) := box27686_25_gram1455_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1455_run64_eq : (box27686_25_gram1455_run32.bind (run row27686Orientation.signs 4 0x21b8b19782b621b6)) = box27686_25_gram1455_run64 := by decide +kernel

private theorem box27686_25_gram1455_run : box27686_25_gram1453_right.bind (run row27686Orientation.signs 68 0x21b8b19782b621b6b1768675b1756175b2659174b753b792b562b28185718621762192a0b398b198b597b1979783a2738273527381732173984391439043b79276929672615287a1b7819571954197318731403184a092a082a032a021a03270a94043a7b18487a384938193a983a2735273a07391439043a07275a1a4715471a371537143717031) = box27686_25_gram1455_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x21b8b19782b621b6b1768675b1756175b2659174b753b792b562b28185718621762192a0b398b198b597b1979783a2738273527381732173984391439043b79276929672615287a1b7819571954197318731403184a092a082a032a021a03270a94043a7b18487a384938193a983a2735273a07391439043a07275a1a4715471a371537143717031 box27686_25_gram1455_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x21b8b19782b621b6b1768675b1756175b2659174b753b792b562b28185718621762192a0b398b198b597b1979783a2738273527381732173984391439043b79276929672615287a1 box27686_25_gram1455_run32_eq (box27686_25_gram1455_run64_eq))

def box27686_25_gram1455 : Tree 12 := .close 68 0x21b8b19782b621b6b1768675b1756175b2659174b753b792b562b28185718621762192a0b398b198b597b1979783a2738273527381732173984391439043b79276929672615287a1b7819571954197318731403184a092a082a032a021a03270a94043a7b18487a384938193a983a2735273a07391439043a07275a1a4715471a371537143717031
private theorem box27686_25_gram1455_checked : box27686_25_gram1455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1453_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1455_run (by decide +kernel)

def box27686_25_gram1453 : Tree 12 := .split 24 0xb793b183b398984084a0978380737653637287a1819398439143403184a0327043a78493a0738073a371537143717031 1 7 (-55487416472573) box27686_25_gram1454 box27686_25_gram1455
private theorem box27686_25_gram1453_checked : box27686_25_gram1453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1452_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1453_run box27686_25_gram1453_left_eq box27686_25_gram1453_right_eq box27686_25_gram1454_checked box27686_25_gram1455_checked

private def box27686_25_gram1456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1452_right.bind (run row27686Orientation.signs 9 0x637276536372403132705371437132717031))).map Grid.toRows)
private def box27686_25_gram1456_run0 : Option (Grid 12) := box27686_25_gram1456_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1456_run0_eq : (box27686_25_gram1452_right.bind (run row27686Orientation.signs 9 0x637276536372403132705371437132717031)) = box27686_25_gram1456_run0 := by decide +kernel

private theorem box27686_25_gram1456_run : box27686_25_gram1452_right.bind (run row27686Orientation.signs 9 0x637276536372403132705371437132717031) = box27686_25_gram1456_run0 :=
  box27686_25_gram1456_run0_eq

private def box27686_25_gram1456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1456_run0 0 0 1 7 (-55487416472573) false).map Grid.toRows)
private def box27686_25_gram1456_left : Option (Grid 12) := box27686_25_gram1456_leftRows.map Grid.ofRows
private theorem box27686_25_gram1456_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1456_run0 0 0 1 7 (-55487416472573) false = box27686_25_gram1456_left := by decide +kernel

private def box27686_25_gram1456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1456_run0 0 0 1 7 (-55487416472573) true).map Grid.toRows)
private def box27686_25_gram1456_right : Option (Grid 12) := box27686_25_gram1456_rightRows.map Grid.ofRows
private theorem box27686_25_gram1456_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1456_run0 0 0 1 7 (-55487416472573) true = box27686_25_gram1456_right := by decide +kernel

private def box27686_25_gram1457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1456_left.bind (run row27686Orientation.signs 32 0x762176806180213086b960a996b89675617597838673817380739843954363526152763287a1957154715371974198a084a03270a940a6758193a98352732173a0738073765391436372607287a175a1a471a37163715371437132717031))).map Grid.toRows)
private def box27686_25_gram1457_run0 : Option (Grid 12) := box27686_25_gram1457_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1457_run0_eq : (box27686_25_gram1456_left.bind (run row27686Orientation.signs 32 0x762176806180213086b960a996b89675617597838673817380739843954363526152763287a1957154715371974198a084a03270a940a6758193a98352732173a0738073765391436372607287a175a1a471a37163715371437132717031)) = box27686_25_gram1457_run0 := by decide +kernel

private def box27686_25_gram1457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1457_run0.bind (run row27686Orientation.signs 15 0x762176806180213086b960a996b896756175978386738173807398439543))).map Grid.toRows)
private def box27686_25_gram1457_run32 : Option (Grid 12) := box27686_25_gram1457_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1457_run32_eq : (box27686_25_gram1457_run0.bind (run row27686Orientation.signs 15 0x762176806180213086b960a996b896756175978386738173807398439543)) = box27686_25_gram1457_run32 := by decide +kernel

private theorem box27686_25_gram1457_run : box27686_25_gram1456_left.bind (run row27686Orientation.signs 47 0x762176806180213086b960a996b89675617597838673817380739843954363526152763287a1957154715371974198a084a03270a940a6758193a98352732173a0738073765391436372607287a175a1a471a37163715371437132717031) = box27686_25_gram1457_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x762176806180213086b960a996b89675617597838673817380739843954363526152763287a1957154715371974198a084a03270a940a6758193a98352732173a0738073765391436372607287a175a1a471a37163715371437132717031 box27686_25_gram1457_run0_eq (box27686_25_gram1457_run32_eq)

def box27686_25_gram1457 : Tree 12 := .close 47 0x762176806180213086b960a996b89675617597838673817380739843954363526152763287a1957154715371974198a084a03270a940a6758193a98352732173a0738073765391436372607287a175a1a471a37163715371437132717031
private theorem box27686_25_gram1457_checked : box27686_25_gram1457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1456_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1457_run (by decide +kernel)

private def box27686_25_gram1458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1456_right.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b896756175978386738073984363526152763287a195719741954184a0a94081935273217380737653984391439043637254715371403184a0327043a7a67587a3a07380737653a072607275a1a471a371637143717031))).map Grid.toRows)
private def box27686_25_gram1458_run0 : Option (Grid 12) := box27686_25_gram1458_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1458_run0_eq : (box27686_25_gram1456_right.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b896756175978386738073984363526152763287a195719741954184a0a94081935273217380737653984391439043637254715371403184a0327043a7a67587a3a07380737653a072607275a1a471a371637143717031)) = box27686_25_gram1458_run0 := by decide +kernel

private def box27686_25_gram1458_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1458_run0.bind (run row27686Orientation.signs 17 0x76217680618086b960a996b896756175978386738073984363526152763287a19571))).map Grid.toRows)
private def box27686_25_gram1458_run32 : Option (Grid 12) := box27686_25_gram1458_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1458_run32_eq : (box27686_25_gram1458_run0.bind (run row27686Orientation.signs 17 0x76217680618086b960a996b896756175978386738073984363526152763287a19571)) = box27686_25_gram1458_run32 := by decide +kernel

private theorem box27686_25_gram1458_run : box27686_25_gram1456_right.bind (run row27686Orientation.signs 49 0x76217680618086b960a996b896756175978386738073984363526152763287a195719741954184a0a94081935273217380737653984391439043637254715371403184a0327043a7a67587a3a07380737653a072607275a1a471a371637143717031) = box27686_25_gram1458_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x76217680618086b960a996b896756175978386738073984363526152763287a195719741954184a0a94081935273217380737653984391439043637254715371403184a0327043a7a67587a3a07380737653a072607275a1a471a371637143717031 box27686_25_gram1458_run0_eq (box27686_25_gram1458_run32_eq)

def box27686_25_gram1458 : Tree 12 := .close 49 0x76217680618086b960a996b896756175978386738073984363526152763287a195719741954184a0a94081935273217380737653984391439043637254715371403184a0327043a7a67587a3a07380737653a072607275a1a471a371637143717031
private theorem box27686_25_gram1458_checked : box27686_25_gram1458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1456_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1458_run (by decide +kernel)

def box27686_25_gram1456 : Tree 12 := .split 9 0x637276536372403132705371437132717031 1 7 (-55487416472573) box27686_25_gram1457 box27686_25_gram1458
private theorem box27686_25_gram1456_checked : box27686_25_gram1456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1452_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1456_run box27686_25_gram1456_left_eq box27686_25_gram1456_right_eq box27686_25_gram1457_checked box27686_25_gram1458_checked

def box27686_25_gram1452 : Tree 12 := .split 10 0xa0519830807387a187a3507375a1a471a3717031 3 7 (96427529165306) box27686_25_gram1453 box27686_25_gram1456
private theorem box27686_25_gram1452_checked : box27686_25_gram1452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1448_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1452_run box27686_25_gram1452_left_eq box27686_25_gram1452_right_eq box27686_25_gram1453_checked box27686_25_gram1456_checked

def box27686_25_gram1448 : Tree 12 := .split 1 0x9230 1 7 (-61157902896872) box27686_25_gram1449 box27686_25_gram1452
private theorem box27686_25_gram1448_checked : box27686_25_gram1448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1446_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1448_run box27686_25_gram1448_left_eq box27686_25_gram1448_right_eq box27686_25_gram1449_checked box27686_25_gram1452_checked

def box27686_25_gram1446 : Tree 12 := .split 1 0x7031 1 10 (106521794291261) box27686_25_gram1447 box27686_25_gram1448
theorem box27686_25_gram1446_checked : box27686_25_gram1446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1445_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1446_run box27686_25_gram1446_left_eq box27686_25_gram1446_right_eq box27686_25_gram1447_checked box27686_25_gram1448_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
