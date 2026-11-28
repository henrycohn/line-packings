module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

/-! # Gram checks for row 36647 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_5_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram348_right.bind (run row36647Orientation.signs 3 0x9154a4517451))).map Grid.toRows)
private def box36647_5_gram370_run0 : Option (Grid 11) := box36647_5_gram370_run0Rows.map Grid.ofRows
private theorem box36647_5_gram370_run0_eq : (box36647_5_gram348_right.bind (run row36647Orientation.signs 3 0x9154a4517451)) = box36647_5_gram370_run0 := by decide +kernel

private theorem box36647_5_gram370_run : box36647_5_gram348_right.bind (run row36647Orientation.signs 3 0x9154a4517451) = box36647_5_gram370_run0 :=
  box36647_5_gram370_run0_eq

private def box36647_5_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram370_run0 0 0 4 6 (-171261116067001) false).map Grid.toRows)
private def box36647_5_gram370_left : Option (Grid 11) := box36647_5_gram370_leftRows.map Grid.ofRows
private theorem box36647_5_gram370_left_eq : splitChild? row36647Orientation.signs box36647_5_gram370_run0 0 0 4 6 (-171261116067001) false = box36647_5_gram370_left := by decide +kernel

private def box36647_5_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram370_run0 0 0 4 6 (-171261116067001) true).map Grid.toRows)
private def box36647_5_gram370_right : Option (Grid 11) := box36647_5_gram370_rightRows.map Grid.ofRows
private theorem box36647_5_gram370_right_eq : splitChild? row36647Orientation.signs box36647_5_gram370_run0 0 0 4 6 (-171261116067001) true = box36647_5_gram370_right := by decide +kernel

private def box36647_5_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram370_left.bind (run row36647Orientation.signs 8 0x21a6615221a6618481a9a9649864a4968694))).map Grid.toRows)
private def box36647_5_gram371_run0 : Option (Grid 11) := box36647_5_gram371_run0Rows.map Grid.ofRows
private theorem box36647_5_gram371_run0_eq : (box36647_5_gram370_left.bind (run row36647Orientation.signs 8 0x21a6615221a6618481a9a9649864a4968694)) = box36647_5_gram371_run0 := by decide +kernel

private def box36647_5_gram371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram371_run0.bind (run row36647Orientation.signs 1 0x21a6))).map Grid.toRows)
private def box36647_5_gram371_run8 : Option (Grid 11) := box36647_5_gram371_run8Rows.map Grid.ofRows
private theorem box36647_5_gram371_run8_eq : (box36647_5_gram371_run0.bind (run row36647Orientation.signs 1 0x21a6)) = box36647_5_gram371_run8 := by decide +kernel

private theorem box36647_5_gram371_run : box36647_5_gram370_left.bind (run row36647Orientation.signs 9 0x21a6615221a6618481a9a9649864a4968694) = box36647_5_gram371_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x21a6615221a6618481a9a9649864a4968694 box36647_5_gram371_run0_eq (box36647_5_gram371_run8_eq)

private def box36647_5_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram371_run8 0 0 5 6 (69117883029706) false).map Grid.toRows)
private def box36647_5_gram371_left : Option (Grid 11) := box36647_5_gram371_leftRows.map Grid.ofRows
private theorem box36647_5_gram371_left_eq : splitChild? row36647Orientation.signs box36647_5_gram371_run8 0 0 5 6 (69117883029706) false = box36647_5_gram371_left := by decide +kernel

private def box36647_5_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram371_run8 0 0 5 6 (69117883029706) true).map Grid.toRows)
private def box36647_5_gram371_right : Option (Grid 11) := box36647_5_gram371_rightRows.map Grid.ofRows
private theorem box36647_5_gram371_right_eq : splitChild? row36647Orientation.signs box36647_5_gram371_run8 0 0 5 6 (69117883029706) true = box36647_5_gram371_right := by decide +kernel

private def box36647_5_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram371_left.bind (run row36647Orientation.signs 8 0x81a96184a96181a995a66184a96181a96152a96121a6618481a9a9616184615281a921a66184a96181a961846152a96181a921a66152a96121a6a2656152))).map Grid.toRows)
private def box36647_5_gram372_run0 : Option (Grid 11) := box36647_5_gram372_run0Rows.map Grid.ofRows
private theorem box36647_5_gram372_run0_eq : (box36647_5_gram371_left.bind (run row36647Orientation.signs 8 0x81a96184a96181a995a66184a96181a96152a96121a6618481a9a9616184615281a921a66184a96181a961846152a96181a921a66152a96121a6a2656152)) = box36647_5_gram372_run0 := by decide +kernel

private def box36647_5_gram372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram372_run0.bind (run row36647Orientation.signs 8 0x81a96184a96181a995a66184a96181a96152a96121a6618481a9a9616184615281a921a66184a96181a961846152))).map Grid.toRows)
private def box36647_5_gram372_run8 : Option (Grid 11) := box36647_5_gram372_run8Rows.map Grid.ofRows
private theorem box36647_5_gram372_run8_eq : (box36647_5_gram372_run0.bind (run row36647Orientation.signs 8 0x81a96184a96181a995a66184a96181a96152a96121a6618481a9a9616184615281a921a66184a96181a961846152)) = box36647_5_gram372_run8 := by decide +kernel

private def box36647_5_gram372_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram372_run8.bind (run row36647Orientation.signs 8 0x81a96184a96181a995a66184a96181a96152a96121a6618481a9a9616184))).map Grid.toRows)
private def box36647_5_gram372_run16 : Option (Grid 11) := box36647_5_gram372_run16Rows.map Grid.ofRows
private theorem box36647_5_gram372_run16_eq : (box36647_5_gram372_run8.bind (run row36647Orientation.signs 8 0x81a96184a96181a995a66184a96181a96152a96121a6618481a9a9616184)) = box36647_5_gram372_run16 := by decide +kernel

private def box36647_5_gram372_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram372_run16.bind (run row36647Orientation.signs 7 0x81a96184a96181a995a66184a961))).map Grid.toRows)
private def box36647_5_gram372_run24 : Option (Grid 11) := box36647_5_gram372_run24Rows.map Grid.ofRows
private theorem box36647_5_gram372_run24_eq : (box36647_5_gram372_run16.bind (run row36647Orientation.signs 7 0x81a96184a96181a995a66184a961)) = box36647_5_gram372_run24 := by decide +kernel

private theorem box36647_5_gram372_run : box36647_5_gram371_left.bind (run row36647Orientation.signs 31 0x81a96184a96181a995a66184a96181a96152a96121a6618481a9a9616184615281a921a66184a96181a961846152a96181a921a66152a96121a6a2656152) = box36647_5_gram372_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x81a96184a96181a995a66184a96181a96152a96121a6618481a9a9616184615281a921a66184a96181a961846152a96181a921a66152a96121a6a2656152 box36647_5_gram372_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x81a96184a96181a995a66184a96181a96152a96121a6618481a9a9616184615281a921a66184a96181a961846152 box36647_5_gram372_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x81a96184a96181a995a66184a96181a96152a96121a6618481a9a9616184 box36647_5_gram372_run16_eq (box36647_5_gram372_run24_eq)))

private def box36647_5_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram372_run24 0 0 4 5 (132957403678015) false).map Grid.toRows)
private def box36647_5_gram372_left : Option (Grid 11) := box36647_5_gram372_leftRows.map Grid.ofRows
private theorem box36647_5_gram372_left_eq : splitChild? row36647Orientation.signs box36647_5_gram372_run24 0 0 4 5 (132957403678015) false = box36647_5_gram372_left := by decide +kernel

private def box36647_5_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram372_run24 0 0 4 5 (132957403678015) true).map Grid.toRows)
private def box36647_5_gram372_right : Option (Grid 11) := box36647_5_gram372_rightRows.map Grid.ofRows
private theorem box36647_5_gram372_right_eq : splitChild? row36647Orientation.signs box36647_5_gram372_run24 0 0 4 5 (132957403678015) true = box36647_5_gram372_right := by decide +kernel

private def box36647_5_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram372_left.bind (run row36647Orientation.signs 8 0x31203210312032103120321031203210312021658254615442518541))).map Grid.toRows)
private def box36647_5_gram373_run0 : Option (Grid 11) := box36647_5_gram373_run0Rows.map Grid.ofRows
private theorem box36647_5_gram373_run0_eq : (box36647_5_gram372_left.bind (run row36647Orientation.signs 8 0x31203210312032103120321031203210312021658254615442518541)) = box36647_5_gram373_run0 := by decide +kernel

private def box36647_5_gram373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram373_run0.bind (run row36647Orientation.signs 6 0x312032103120321031203210))).map Grid.toRows)
private def box36647_5_gram373_run8 : Option (Grid 11) := box36647_5_gram373_run8Rows.map Grid.ofRows
private theorem box36647_5_gram373_run8_eq : (box36647_5_gram373_run0.bind (run row36647Orientation.signs 6 0x312032103120321031203210)) = box36647_5_gram373_run8 := by decide +kernel

private theorem box36647_5_gram373_run : box36647_5_gram372_left.bind (run row36647Orientation.signs 14 0x31203210312032103120321031203210312021658254615442518541) = box36647_5_gram373_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x31203210312032103120321031203210312021658254615442518541 box36647_5_gram373_run0_eq (box36647_5_gram373_run8_eq)

private def box36647_5_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram373_run8 0 0 4 6 (-184029020196663) false).map Grid.toRows)
private def box36647_5_gram373_left : Option (Grid 11) := box36647_5_gram373_leftRows.map Grid.ofRows
private theorem box36647_5_gram373_left_eq : splitChild? row36647Orientation.signs box36647_5_gram373_run8 0 0 4 6 (-184029020196663) false = box36647_5_gram373_left := by decide +kernel

private def box36647_5_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram373_run8 0 0 4 6 (-184029020196663) true).map Grid.toRows)
private def box36647_5_gram373_right : Option (Grid 11) := box36647_5_gram373_rightRows.map Grid.ofRows
private theorem box36647_5_gram373_right_eq : splitChild? row36647Orientation.signs box36647_5_gram373_run8 0 0 4 6 (-184029020196663) true = box36647_5_gram373_right := by decide +kernel

private def box36647_5_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram373_left.bind (run row36647Orientation.signs 8 0x86a9986486a9a961915442a6869476949864956486546154))).map Grid.toRows)
private def box36647_5_gram374_run0 : Option (Grid 11) := box36647_5_gram374_run0Rows.map Grid.ofRows
private theorem box36647_5_gram374_run0_eq : (box36647_5_gram373_left.bind (run row36647Orientation.signs 8 0x86a9986486a9a961915442a6869476949864956486546154)) = box36647_5_gram374_run0 := by decide +kernel

private def box36647_5_gram374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram374_run0.bind (run row36647Orientation.signs 4 0x86a9986486a9a961))).map Grid.toRows)
private def box36647_5_gram374_run8 : Option (Grid 11) := box36647_5_gram374_run8Rows.map Grid.ofRows
private theorem box36647_5_gram374_run8_eq : (box36647_5_gram374_run0.bind (run row36647Orientation.signs 4 0x86a9986486a9a961)) = box36647_5_gram374_run8 := by decide +kernel

private theorem box36647_5_gram374_run : box36647_5_gram373_left.bind (run row36647Orientation.signs 12 0x86a9986486a9a961915442a6869476949864956486546154) = box36647_5_gram374_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x86a9986486a9a961915442a6869476949864956486546154 box36647_5_gram374_run0_eq (box36647_5_gram374_run8_eq)

private def box36647_5_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram374_run8 0 0 5 6 (56349978900044) false).map Grid.toRows)
private def box36647_5_gram374_left : Option (Grid 11) := box36647_5_gram374_leftRows.map Grid.ofRows
private theorem box36647_5_gram374_left_eq : splitChild? row36647Orientation.signs box36647_5_gram374_run8 0 0 5 6 (56349978900044) false = box36647_5_gram374_left := by decide +kernel

private def box36647_5_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram374_run8 0 0 5 6 (56349978900044) true).map Grid.toRows)
private def box36647_5_gram374_right : Option (Grid 11) := box36647_5_gram374_rightRows.map Grid.ofRows
private theorem box36647_5_gram374_right_eq : splitChild? row36647Orientation.signs box36647_5_gram374_run8 0 0 5 6 (56349978900044) true = box36647_5_gram374_right := by decide +kernel

private def box36647_5_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram374_left.bind (run row36647Orientation.signs 8 0x743243803240431080a940a8a0848073879274929842a0427042a9614051502182a992a67495a465a2654265a1652165986495646154a06260525042))).map Grid.toRows)
private def box36647_5_gram375_run0 : Option (Grid 11) := box36647_5_gram375_run0Rows.map Grid.ofRows
private theorem box36647_5_gram375_run0_eq : (box36647_5_gram374_left.bind (run row36647Orientation.signs 8 0x743243803240431080a940a8a0848073879274929842a0427042a9614051502182a992a67495a465a2654265a1652165986495646154a06260525042)) = box36647_5_gram375_run0 := by decide +kernel

private def box36647_5_gram375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram375_run0.bind (run row36647Orientation.signs 8 0x743243803240431080a940a8a0848073879274929842a0427042a9614051502182a992a67495a465a2654265))).map Grid.toRows)
private def box36647_5_gram375_run8 : Option (Grid 11) := box36647_5_gram375_run8Rows.map Grid.ofRows
private theorem box36647_5_gram375_run8_eq : (box36647_5_gram375_run0.bind (run row36647Orientation.signs 8 0x743243803240431080a940a8a0848073879274929842a0427042a9614051502182a992a67495a465a2654265)) = box36647_5_gram375_run8 := by decide +kernel

private def box36647_5_gram375_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram375_run8.bind (run row36647Orientation.signs 8 0x743243803240431080a940a8a0848073879274929842a0427042a961))).map Grid.toRows)
private def box36647_5_gram375_run16 : Option (Grid 11) := box36647_5_gram375_run16Rows.map Grid.ofRows
private theorem box36647_5_gram375_run16_eq : (box36647_5_gram375_run8.bind (run row36647Orientation.signs 8 0x743243803240431080a940a8a0848073879274929842a0427042a961)) = box36647_5_gram375_run16 := by decide +kernel

private def box36647_5_gram375_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram375_run16.bind (run row36647Orientation.signs 6 0x743243803240431080a940a8))).map Grid.toRows)
private def box36647_5_gram375_run24 : Option (Grid 11) := box36647_5_gram375_run24Rows.map Grid.ofRows
private theorem box36647_5_gram375_run24_eq : (box36647_5_gram375_run16.bind (run row36647Orientation.signs 6 0x743243803240431080a940a8)) = box36647_5_gram375_run24 := by decide +kernel

private theorem box36647_5_gram375_run : box36647_5_gram374_left.bind (run row36647Orientation.signs 30 0x743243803240431080a940a8a0848073879274929842a0427042a9614051502182a992a67495a465a2654265a1652165986495646154a06260525042) = box36647_5_gram375_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x743243803240431080a940a8a0848073879274929842a0427042a9614051502182a992a67495a465a2654265a1652165986495646154a06260525042 box36647_5_gram375_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x743243803240431080a940a8a0848073879274929842a0427042a9614051502182a992a67495a465a2654265 box36647_5_gram375_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x743243803240431080a940a8a0848073879274929842a0427042a961 box36647_5_gram375_run16_eq (box36647_5_gram375_run24_eq)))

def box36647_5_gram375 : Tree 11 := .close 30 0x743243803240431080a940a8a0848073879274929842a0427042a9614051502182a992a67495a465a2654265a1652165986495646154a06260525042
private theorem box36647_5_gram375_checked : box36647_5_gram375.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram374_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram375_run (by decide +kernel)

private def box36647_5_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram374_right.bind (run row36647Orientation.signs 8 0x70437492438243727452704270324051321082a9319792a672a5a76598649164915471547492504293a1a7917691a9614051502186a992a674957195a2654265a16521659864956486549154615461529561))).map Grid.toRows)
private def box36647_5_gram376_run0 : Option (Grid 11) := box36647_5_gram376_run0Rows.map Grid.ofRows
private theorem box36647_5_gram376_run0_eq : (box36647_5_gram374_right.bind (run row36647Orientation.signs 8 0x70437492438243727452704270324051321082a9319792a672a5a76598649164915471547492504293a1a7917691a9614051502186a992a674957195a2654265a16521659864956486549154615461529561)) = box36647_5_gram376_run0 := by decide +kernel

private def box36647_5_gram376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram376_run0.bind (run row36647Orientation.signs 8 0x70437492438243727452704270324051321082a9319792a672a5a76598649164915471547492504293a1a7917691a9614051502186a992a674957195a2654265a165))).map Grid.toRows)
private def box36647_5_gram376_run8 : Option (Grid 11) := box36647_5_gram376_run8Rows.map Grid.ofRows
private theorem box36647_5_gram376_run8_eq : (box36647_5_gram376_run0.bind (run row36647Orientation.signs 8 0x70437492438243727452704270324051321082a9319792a672a5a76598649164915471547492504293a1a7917691a9614051502186a992a674957195a2654265a165)) = box36647_5_gram376_run8 := by decide +kernel

private def box36647_5_gram376_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram376_run8.bind (run row36647Orientation.signs 8 0x70437492438243727452704270324051321082a9319792a672a5a76598649164915471547492504293a1a7917691a9614051))).map Grid.toRows)
private def box36647_5_gram376_run16 : Option (Grid 11) := box36647_5_gram376_run16Rows.map Grid.ofRows
private theorem box36647_5_gram376_run16_eq : (box36647_5_gram376_run8.bind (run row36647Orientation.signs 8 0x70437492438243727452704270324051321082a9319792a672a5a76598649164915471547492504293a1a7917691a9614051)) = box36647_5_gram376_run16 := by decide +kernel

private def box36647_5_gram376_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram376_run16.bind (run row36647Orientation.signs 8 0x70437492438243727452704270324051321082a9319792a672a5a765986491649154))).map Grid.toRows)
private def box36647_5_gram376_run24 : Option (Grid 11) := box36647_5_gram376_run24Rows.map Grid.ofRows
private theorem box36647_5_gram376_run24_eq : (box36647_5_gram376_run16.bind (run row36647Orientation.signs 8 0x70437492438243727452704270324051321082a9319792a672a5a765986491649154)) = box36647_5_gram376_run24 := by decide +kernel

private def box36647_5_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram376_run24.bind (run row36647Orientation.signs 8 0x704374924382437274527042703240513210))).map Grid.toRows)
private def box36647_5_gram376_run32 : Option (Grid 11) := box36647_5_gram376_run32Rows.map Grid.ofRows
private theorem box36647_5_gram376_run32_eq : (box36647_5_gram376_run24.bind (run row36647Orientation.signs 8 0x704374924382437274527042703240513210)) = box36647_5_gram376_run32 := by decide +kernel

private def box36647_5_gram376_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram376_run32.bind (run row36647Orientation.signs 1 0x7043))).map Grid.toRows)
private def box36647_5_gram376_run40 : Option (Grid 11) := box36647_5_gram376_run40Rows.map Grid.ofRows
private theorem box36647_5_gram376_run40_eq : (box36647_5_gram376_run32.bind (run row36647Orientation.signs 1 0x7043)) = box36647_5_gram376_run40 := by decide +kernel

private theorem box36647_5_gram376_run : box36647_5_gram374_right.bind (run row36647Orientation.signs 41 0x70437492438243727452704270324051321082a9319792a672a5a76598649164915471547492504293a1a7917691a9614051502186a992a674957195a2654265a16521659864956486549154615461529561) = box36647_5_gram376_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x70437492438243727452704270324051321082a9319792a672a5a76598649164915471547492504293a1a7917691a9614051502186a992a674957195a2654265a16521659864956486549154615461529561 box36647_5_gram376_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x70437492438243727452704270324051321082a9319792a672a5a76598649164915471547492504293a1a7917691a9614051502186a992a674957195a2654265a165 box36647_5_gram376_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x70437492438243727452704270324051321082a9319792a672a5a76598649164915471547492504293a1a7917691a9614051 box36647_5_gram376_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x70437492438243727452704270324051321082a9319792a672a5a765986491649154 box36647_5_gram376_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x704374924382437274527042703240513210 box36647_5_gram376_run32_eq (box36647_5_gram376_run40_eq)))))

def box36647_5_gram376 : Tree 11 := .close 41 0x70437492438243727452704270324051321082a9319792a672a5a76598649164915471547492504293a1a7917691a9614051502186a992a674957195a2654265a16521659864956486549154615461529561
private theorem box36647_5_gram376_checked : box36647_5_gram376.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram374_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram376_run (by decide +kernel)

def box36647_5_gram374 : Tree 11 := .split 12 0x86a9986486a9a961915442a6869476949864956486546154 5 6 (56349978900044) box36647_5_gram375 box36647_5_gram376
private theorem box36647_5_gram374_checked : box36647_5_gram374.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram373_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram374_run box36647_5_gram374_left_eq box36647_5_gram374_right_eq box36647_5_gram375_checked box36647_5_gram376_checked

private def box36647_5_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram373_right.bind (run row36647Orientation.signs 3 0x654242a6a465))).map Grid.toRows)
private def box36647_5_gram377_run0 : Option (Grid 11) := box36647_5_gram377_run0Rows.map Grid.ofRows
private theorem box36647_5_gram377_run0_eq : (box36647_5_gram373_right.bind (run row36647Orientation.signs 3 0x654242a6a465)) = box36647_5_gram377_run0 := by decide +kernel

private theorem box36647_5_gram377_run : box36647_5_gram373_right.bind (run row36647Orientation.signs 3 0x654242a6a465) = box36647_5_gram377_run0 :=
  box36647_5_gram377_run0_eq

def box36647_5_gram377 : Tree 11 := .close 3 0x654242a6a465
private theorem box36647_5_gram377_checked : box36647_5_gram377.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram373_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram377_run (by decide +kernel)

def box36647_5_gram373 : Tree 11 := .split 14 0x31203210312032103120321031203210312021658254615442518541 4 6 (-184029020196663) box36647_5_gram374 box36647_5_gram377
private theorem box36647_5_gram373_checked : box36647_5_gram373.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram372_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram373_run box36647_5_gram373_left_eq box36647_5_gram373_right_eq box36647_5_gram374_checked box36647_5_gram377_checked

private def box36647_5_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram372_right.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742a042704282a942a6a47574927496769192a67154a9614051749682549154a052504295a176914251312082a642a62165769461849864865491547154a4517451))).map Grid.toRows)
private def box36647_5_gram378_run0 : Option (Grid 11) := box36647_5_gram378_run0Rows.map Grid.ofRows
private theorem box36647_5_gram378_run0_eq : (box36647_5_gram372_right.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742a042704282a942a6a47574927496769192a67154a9614051749682549154a052504295a176914251312082a642a62165769461849864865491547154a4517451)) = box36647_5_gram378_run0 := by decide +kernel

private def box36647_5_gram378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram378_run0.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742a042704282a942a6a47574927496769192a67154a9614051749682549154a052504295a176914251312082a642a62165))).map Grid.toRows)
private def box36647_5_gram378_run8 : Option (Grid 11) := box36647_5_gram378_run8Rows.map Grid.ofRows
private theorem box36647_5_gram378_run8_eq : (box36647_5_gram378_run0.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742a042704282a942a6a47574927496769192a67154a9614051749682549154a052504295a176914251312082a642a62165)) = box36647_5_gram378_run8 := by decide +kernel

private def box36647_5_gram378_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram378_run8.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742a042704282a942a6a47574927496769192a67154a9614051749682549154a052))).map Grid.toRows)
private def box36647_5_gram378_run16 : Option (Grid 11) := box36647_5_gram378_run16Rows.map Grid.ofRows
private theorem box36647_5_gram378_run16_eq : (box36647_5_gram378_run8.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742a042704282a942a6a47574927496769192a67154a9614051749682549154a052)) = box36647_5_gram378_run16 := by decide +kernel

private def box36647_5_gram378_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram378_run16.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742a042704282a942a6a475749274967691))).map Grid.toRows)
private def box36647_5_gram378_run24 : Option (Grid 11) := box36647_5_gram378_run24Rows.map Grid.ofRows
private theorem box36647_5_gram378_run24_eq : (box36647_5_gram378_run16.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742a042704282a942a6a475749274967691)) = box36647_5_gram378_run24 := by decide +kernel

private def box36647_5_gram378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram378_run24.bind (run row36647Orientation.signs 7 0x87323240431040a8a08480738742))).map Grid.toRows)
private def box36647_5_gram378_run32 : Option (Grid 11) := box36647_5_gram378_run32Rows.map Grid.ofRows
private theorem box36647_5_gram378_run32_eq : (box36647_5_gram378_run24.bind (run row36647Orientation.signs 7 0x87323240431040a8a08480738742)) = box36647_5_gram378_run32 := by decide +kernel

private theorem box36647_5_gram378_run : box36647_5_gram372_right.bind (run row36647Orientation.signs 39 0x87323240431040a8a08480738742a042704282a942a6a47574927496769192a67154a9614051749682549154a052504295a176914251312082a642a62165769461849864865491547154a4517451) = box36647_5_gram378_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x87323240431040a8a08480738742a042704282a942a6a47574927496769192a67154a9614051749682549154a052504295a176914251312082a642a62165769461849864865491547154a4517451 box36647_5_gram378_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x87323240431040a8a08480738742a042704282a942a6a47574927496769192a67154a9614051749682549154a052504295a176914251312082a642a62165 box36647_5_gram378_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x87323240431040a8a08480738742a042704282a942a6a47574927496769192a67154a9614051749682549154a052 box36647_5_gram378_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x87323240431040a8a08480738742a042704282a942a6a475749274967691 box36647_5_gram378_run24_eq (box36647_5_gram378_run32_eq))))

def box36647_5_gram378 : Tree 11 := .close 39 0x87323240431040a8a08480738742a042704282a942a6a47574927496769192a67154a9614051749682549154a052504295a176914251312082a642a62165769461849864865491547154a4517451
private theorem box36647_5_gram378_checked : box36647_5_gram378.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram372_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram378_run (by decide +kernel)

def box36647_5_gram372 : Tree 11 := .split 31 0x81a96184a96181a995a66184a96181a96152a96121a6618481a9a9616184615281a921a66184a96181a961846152a96181a921a66152a96121a6a2656152 4 5 (132957403678015) box36647_5_gram373 box36647_5_gram378
private theorem box36647_5_gram372_checked : box36647_5_gram372.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram371_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram372_run box36647_5_gram372_left_eq box36647_5_gram372_right_eq box36647_5_gram373_checked box36647_5_gram378_checked

private def box36647_5_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram371_right.bind (run row36647Orientation.signs 8 0x9154956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a66184a96181a991546152a96142a621a6a2656184956486546152))).map Grid.toRows)
private def box36647_5_gram379_run0 : Option (Grid 11) := box36647_5_gram379_run0Rows.map Grid.ofRows
private theorem box36647_5_gram379_run0_eq : (box36647_5_gram371_right.bind (run row36647Orientation.signs 8 0x9154956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a66184a96181a991546152a96142a621a6a2656184956486546152)) = box36647_5_gram379_run0 := by decide +kernel

private def box36647_5_gram379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram379_run0.bind (run row36647Orientation.signs 8 0x9154956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a66184a96181a991546152))).map Grid.toRows)
private def box36647_5_gram379_run8 : Option (Grid 11) := box36647_5_gram379_run8Rows.map Grid.ofRows
private theorem box36647_5_gram379_run8_eq : (box36647_5_gram379_run0.bind (run row36647Orientation.signs 8 0x9154956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a66184a96181a991546152)) = box36647_5_gram379_run8 := by decide +kernel

private def box36647_5_gram379_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram379_run8.bind (run row36647Orientation.signs 8 0x9154956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154))).map Grid.toRows)
private def box36647_5_gram379_run16 : Option (Grid 11) := box36647_5_gram379_run16Rows.map Grid.ofRows
private theorem box36647_5_gram379_run16_eq : (box36647_5_gram379_run8.bind (run row36647Orientation.signs 8 0x9154956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154)) = box36647_5_gram379_run16 := by decide +kernel

private def box36647_5_gram379_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram379_run16.bind (run row36647Orientation.signs 8 0x9154956195a69154a961956195a69154a961956195a69154a961956195a69154))).map Grid.toRows)
private def box36647_5_gram379_run24 : Option (Grid 11) := box36647_5_gram379_run24Rows.map Grid.ofRows
private theorem box36647_5_gram379_run24_eq : (box36647_5_gram379_run16.bind (run row36647Orientation.signs 8 0x9154956195a69154a961956195a69154a961956195a69154a961956195a69154)) = box36647_5_gram379_run24 := by decide +kernel

private def box36647_5_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram379_run24.bind (run row36647Orientation.signs 8 0x9154956195a69154a961956195a69154))).map Grid.toRows)
private def box36647_5_gram379_run32 : Option (Grid 11) := box36647_5_gram379_run32Rows.map Grid.ofRows
private theorem box36647_5_gram379_run32_eq : (box36647_5_gram379_run24.bind (run row36647Orientation.signs 8 0x9154956195a69154a961956195a69154)) = box36647_5_gram379_run32 := by decide +kernel

private theorem box36647_5_gram379_run : box36647_5_gram371_right.bind (run row36647Orientation.signs 40 0x9154956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a66184a96181a991546152a96142a621a6a2656184956486546152) = box36647_5_gram379_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x9154956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a66184a96181a991546152a96142a621a6a2656184956486546152 box36647_5_gram379_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x9154956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a66184a96181a991546152 box36647_5_gram379_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x9154956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154 box36647_5_gram379_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x9154956195a69154a961956195a69154a961956195a69154a961956195a69154 box36647_5_gram379_run24_eq (box36647_5_gram379_run32_eq))))

private def box36647_5_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram379_run32 0 0 4 5 (132957403678015) false).map Grid.toRows)
private def box36647_5_gram379_left : Option (Grid 11) := box36647_5_gram379_leftRows.map Grid.ofRows
private theorem box36647_5_gram379_left_eq : splitChild? row36647Orientation.signs box36647_5_gram379_run32 0 0 4 5 (132957403678015) false = box36647_5_gram379_left := by decide +kernel

private def box36647_5_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram379_run32 0 0 4 5 (132957403678015) true).map Grid.toRows)
private def box36647_5_gram379_right : Option (Grid 11) := box36647_5_gram379_rightRows.map Grid.ofRows
private theorem box36647_5_gram379_right_eq : splitChild? row36647Orientation.signs box36647_5_gram379_run32 0 0 4 5 (132957403678015) true = box36647_5_gram379_right := by decide +kernel

private def box36647_5_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram379_left.bind (run row36647Orientation.signs 8 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a8915471547492745270428691a391a961956182a67496927672a5a7659154937276919561327095a6927672a59154715474527042a7917691a961956195a6749672a5915471547452a7917691a961956195a676a572a59154a791a9619561405131202165618498648654825491547154a0525042956142518541))).map Grid.toRows)
private def box36647_5_gram380_run0 : Option (Grid 11) := box36647_5_gram380_run0Rows.map Grid.ofRows
private theorem box36647_5_gram380_run0_eq : (box36647_5_gram379_left.bind (run row36647Orientation.signs 8 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a8915471547492745270428691a391a961956182a67496927672a5a7659154937276919561327095a6927672a59154715474527042a7917691a961956195a6749672a5915471547452a7917691a961956195a676a572a59154a791a9619561405131202165618498648654825491547154a0525042956142518541)) = box36647_5_gram380_run0 := by decide +kernel

private def box36647_5_gram380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram380_run0.bind (run row36647Orientation.signs 8 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a8915471547492745270428691a391a961956182a67496927672a5a7659154937276919561327095a6927672a59154715474527042a7917691a961956195a6749672a5915471547452a7917691a961956195a676a572a59154a791a9619561405131202165618498648654))).map Grid.toRows)
private def box36647_5_gram380_run8 : Option (Grid 11) := box36647_5_gram380_run8Rows.map Grid.ofRows
private theorem box36647_5_gram380_run8_eq : (box36647_5_gram380_run0.bind (run row36647Orientation.signs 8 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a8915471547492745270428691a391a961956182a67496927672a5a7659154937276919561327095a6927672a59154715474527042a7917691a961956195a6749672a5915471547452a7917691a961956195a676a572a59154a791a9619561405131202165618498648654)) = box36647_5_gram380_run8 := by decide +kernel

private def box36647_5_gram380_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram380_run8.bind (run row36647Orientation.signs 8 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a8915471547492745270428691a391a961956182a67496927672a5a7659154937276919561327095a6927672a59154715474527042a7917691a961956195a6749672a5915471547452a7917691a961956195a676a572a59154a791))).map Grid.toRows)
private def box36647_5_gram380_run16 : Option (Grid 11) := box36647_5_gram380_run16Rows.map Grid.ofRows
private theorem box36647_5_gram380_run16_eq : (box36647_5_gram380_run8.bind (run row36647Orientation.signs 8 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a8915471547492745270428691a391a961956182a67496927672a5a7659154937276919561327095a6927672a59154715474527042a7917691a961956195a6749672a5915471547452a7917691a961956195a676a572a59154a791)) = box36647_5_gram380_run16 := by decide +kernel

private def box36647_5_gram380_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram380_run16.bind (run row36647Orientation.signs 8 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a8915471547492745270428691a391a961956182a67496927672a5a7659154937276919561327095a6927672a59154715474527042a7917691a961956195a6749672a5915471547452a791))).map Grid.toRows)
private def box36647_5_gram380_run24 : Option (Grid 11) := box36647_5_gram380_run24Rows.map Grid.ofRows
private theorem box36647_5_gram380_run24_eq : (box36647_5_gram380_run16.bind (run row36647Orientation.signs 8 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a8915471547492745270428691a391a961956182a67496927672a5a7659154937276919561327095a6927672a59154715474527042a7917691a961956195a6749672a5915471547452a791)) = box36647_5_gram380_run24 := by decide +kernel

private def box36647_5_gram380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram380_run24.bind (run row36647Orientation.signs 8 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a8915471547492745270428691a391a961956182a67496927672a5a7659154937276919561327095a6927672a59154715474527042a7917691a961))).map Grid.toRows)
private def box36647_5_gram380_run32 : Option (Grid 11) := box36647_5_gram380_run32Rows.map Grid.ofRows
private theorem box36647_5_gram380_run32_eq : (box36647_5_gram380_run24.bind (run row36647Orientation.signs 8 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a8915471547492745270428691a391a961956182a67496927672a5a7659154937276919561327095a6927672a59154715474527042a7917691a961)) = box36647_5_gram380_run32 := by decide +kernel

private def box36647_5_gram380_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram380_run32.bind (run row36647Orientation.signs 8 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a8915471547492745270428691a391a961956182a67496927672a5a7659154937276919561327095a69276))).map Grid.toRows)
private def box36647_5_gram380_run40 : Option (Grid 11) := box36647_5_gram380_run40Rows.map Grid.ofRows
private theorem box36647_5_gram380_run40_eq : (box36647_5_gram380_run32.bind (run row36647Orientation.signs 8 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a8915471547492745270428691a391a961956182a67496927672a5a7659154937276919561327095a69276)) = box36647_5_gram380_run40 := by decide +kernel

private def box36647_5_gram380_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram380_run40.bind (run row36647Orientation.signs 8 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a8915471547492745270428691a391a961956182a67496927672a5))).map Grid.toRows)
private def box36647_5_gram380_run48 : Option (Grid 11) := box36647_5_gram380_run48Rows.map Grid.ofRows
private theorem box36647_5_gram380_run48_eq : (box36647_5_gram380_run40.bind (run row36647Orientation.signs 8 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a8915471547492745270428691a391a961956182a67496927672a5)) = box36647_5_gram380_run48 := by decide +kernel

private def box36647_5_gram380_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram380_run48.bind (run row36647Orientation.signs 8 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a891547154749274527042))).map Grid.toRows)
private def box36647_5_gram380_run56 : Option (Grid 11) := box36647_5_gram380_run56Rows.map Grid.ofRows
private theorem box36647_5_gram380_run56_eq : (box36647_5_gram380_run48.bind (run row36647Orientation.signs 8 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a891547154749274527042)) = box36647_5_gram380_run56 := by decide +kernel

private def box36647_5_gram380_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram380_run56.bind (run row36647Orientation.signs 8 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a04270427691))).map Grid.toRows)
private def box36647_5_gram380_run64 : Option (Grid 11) := box36647_5_gram380_run64Rows.map Grid.ofRows
private theorem box36647_5_gram380_run64_eq : (box36647_5_gram380_run56.bind (run row36647Orientation.signs 8 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a04270427691)) = box36647_5_gram380_run64 := by decide +kernel

private def box36647_5_gram380_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram380_run64.bind (run row36647Orientation.signs 8 0x704374924382708240824372874280428732703240a1a4808230321082a642969276))).map Grid.toRows)
private def box36647_5_gram380_run72 : Option (Grid 11) := box36647_5_gram380_run72Rows.map Grid.ofRows
private theorem box36647_5_gram380_run72_eq : (box36647_5_gram380_run64.bind (run row36647Orientation.signs 8 0x704374924382708240824372874280428732703240a1a4808230321082a642969276)) = box36647_5_gram380_run72 := by decide +kernel

private def box36647_5_gram380_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram380_run72.bind (run row36647Orientation.signs 8 0x704374924382708240824372874280428732))).map Grid.toRows)
private def box36647_5_gram380_run80 : Option (Grid 11) := box36647_5_gram380_run80Rows.map Grid.ofRows
private theorem box36647_5_gram380_run80_eq : (box36647_5_gram380_run72.bind (run row36647Orientation.signs 8 0x704374924382708240824372874280428732)) = box36647_5_gram380_run80 := by decide +kernel

private def box36647_5_gram380_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram380_run80.bind (run row36647Orientation.signs 1 0x7043))).map Grid.toRows)
private def box36647_5_gram380_run88 : Option (Grid 11) := box36647_5_gram380_run88Rows.map Grid.ofRows
private theorem box36647_5_gram380_run88_eq : (box36647_5_gram380_run80.bind (run row36647Orientation.signs 1 0x7043)) = box36647_5_gram380_run88 := by decide +kernel

private theorem box36647_5_gram380_run : box36647_5_gram379_left.bind (run row36647Orientation.signs 89 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a8915471547492745270428691a391a961956182a67496927672a5a7659154937276919561327095a6927672a59154715474527042a7917691a961956195a6749672a5915471547452a7917691a961956195a676a572a59154a791a9619561405131202165618498648654825491547154a0525042956142518541) = box36647_5_gram380_run88 :=
  run_from_eq row36647Orientation.signs 8 81 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a8915471547492745270428691a391a961956182a67496927672a5a7659154937276919561327095a6927672a59154715474527042a7917691a961956195a6749672a5915471547452a7917691a961956195a676a572a59154a791a9619561405131202165618498648654825491547154a0525042956142518541 box36647_5_gram380_run0_eq (run_from_eq row36647Orientation.signs 8 73 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a8915471547492745270428691a391a961956182a67496927672a5a7659154937276919561327095a6927672a59154715474527042a7917691a961956195a6749672a5915471547452a7917691a961956195a676a572a59154a791a9619561405131202165618498648654 box36647_5_gram380_run8_eq (run_from_eq row36647Orientation.signs 8 65 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a8915471547492745270428691a391a961956182a67496927672a5a7659154937276919561327095a6927672a59154715474527042a7917691a961956195a6749672a5915471547452a7917691a961956195a676a572a59154a791 box36647_5_gram380_run16_eq (run_from_eq row36647Orientation.signs 8 57 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a8915471547492745270428691a391a961956182a67496927672a5a7659154937276919561327095a6927672a59154715474527042a7917691a961956195a6749672a5915471547452a791 box36647_5_gram380_run24_eq (run_from_eq row36647Orientation.signs 8 49 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a8915471547492745270428691a391a961956182a67496927672a5a7659154937276919561327095a6927672a59154715474527042a7917691a961 box36647_5_gram380_run32_eq (run_from_eq row36647Orientation.signs 8 41 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a8915471547492745270428691a391a961956182a67496927672a5a7659154937276919561327095a69276 box36647_5_gram380_run40_eq (run_from_eq row36647Orientation.signs 8 33 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a8915471547492745270428691a391a961956182a67496927672a5 box36647_5_gram380_run48_eq (run_from_eq row36647Orientation.signs 8 25 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a891547154749274527042 box36647_5_gram380_run56_eq (run_from_eq row36647Orientation.signs 8 17 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a04270427691 box36647_5_gram380_run64_eq (run_from_eq row36647Orientation.signs 8 9 0x704374924382708240824372874280428732703240a1a4808230321082a642969276 box36647_5_gram380_run72_eq (run_from_eq row36647Orientation.signs 8 1 0x704374924382708240824372874280428732 box36647_5_gram380_run80_eq (box36647_5_gram380_run88_eq)))))))))))

def box36647_5_gram380 : Tree 11 := .close 89 0x704374924382708240824372874280428732703240a1a4808230321082a6429692763176a084807363728742a042704276919271327063a8915471547492745270428691a391a961956182a67496927672a5a7659154937276919561327095a6927672a59154715474527042a7917691a961956195a6749672a5915471547452a7917691a961956195a676a572a59154a791a9619561405131202165618498648654825491547154a0525042956142518541
private theorem box36647_5_gram380_checked : box36647_5_gram380.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram379_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram380_run (by decide +kernel)

private def box36647_5_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram379_right.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742a0427042749642969276a475a76592a47691a475a7659154715474529561405195a6749672a5825491545042a7917691a96195614251312082a6216576946184865491547154a05274515041))).map Grid.toRows)
private def box36647_5_gram381_run0 : Option (Grid 11) := box36647_5_gram381_run0Rows.map Grid.ofRows
private theorem box36647_5_gram381_run0_eq : (box36647_5_gram379_right.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742a0427042749642969276a475a76592a47691a475a7659154715474529561405195a6749672a5825491545042a7917691a96195614251312082a6216576946184865491547154a05274515041)) = box36647_5_gram381_run0 := by decide +kernel

private def box36647_5_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram381_run0.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742a0427042749642969276a475a76592a47691a475a7659154715474529561405195a6749672a5825491545042a7917691a96195614251312082a62165))).map Grid.toRows)
private def box36647_5_gram381_run8 : Option (Grid 11) := box36647_5_gram381_run8Rows.map Grid.ofRows
private theorem box36647_5_gram381_run8_eq : (box36647_5_gram381_run0.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742a0427042749642969276a475a76592a47691a475a7659154715474529561405195a6749672a5825491545042a7917691a96195614251312082a62165)) = box36647_5_gram381_run8 := by decide +kernel

private def box36647_5_gram381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram381_run8.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742a0427042749642969276a475a76592a47691a475a7659154715474529561405195a6749672a5825491545042))).map Grid.toRows)
private def box36647_5_gram381_run16 : Option (Grid 11) := box36647_5_gram381_run16Rows.map Grid.ofRows
private theorem box36647_5_gram381_run16_eq : (box36647_5_gram381_run8.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742a0427042749642969276a475a76592a47691a475a7659154715474529561405195a6749672a5825491545042)) = box36647_5_gram381_run16 := by decide +kernel

private def box36647_5_gram381_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram381_run16.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742a0427042749642969276a475a76592a47691a475a765915471547452))).map Grid.toRows)
private def box36647_5_gram381_run24 : Option (Grid 11) := box36647_5_gram381_run24Rows.map Grid.ofRows
private theorem box36647_5_gram381_run24_eq : (box36647_5_gram381_run16.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742a0427042749642969276a475a76592a47691a475a765915471547452)) = box36647_5_gram381_run24 := by decide +kernel

private def box36647_5_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram381_run24.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742a0427042749642969276a475))).map Grid.toRows)
private def box36647_5_gram381_run32 : Option (Grid 11) := box36647_5_gram381_run32Rows.map Grid.ofRows
private theorem box36647_5_gram381_run32_eq : (box36647_5_gram381_run24.bind (run row36647Orientation.signs 8 0x87323240431040a8a08480738742a0427042749642969276a475)) = box36647_5_gram381_run32 := by decide +kernel

private def box36647_5_gram381_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram381_run32.bind (run row36647Orientation.signs 5 0x87323240431040a8a084))).map Grid.toRows)
private def box36647_5_gram381_run40 : Option (Grid 11) := box36647_5_gram381_run40Rows.map Grid.ofRows
private theorem box36647_5_gram381_run40_eq : (box36647_5_gram381_run32.bind (run row36647Orientation.signs 5 0x87323240431040a8a084)) = box36647_5_gram381_run40 := by decide +kernel

private theorem box36647_5_gram381_run : box36647_5_gram379_right.bind (run row36647Orientation.signs 45 0x87323240431040a8a08480738742a0427042749642969276a475a76592a47691a475a7659154715474529561405195a6749672a5825491545042a7917691a96195614251312082a6216576946184865491547154a05274515041) = box36647_5_gram381_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x87323240431040a8a08480738742a0427042749642969276a475a76592a47691a475a7659154715474529561405195a6749672a5825491545042a7917691a96195614251312082a6216576946184865491547154a05274515041 box36647_5_gram381_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x87323240431040a8a08480738742a0427042749642969276a475a76592a47691a475a7659154715474529561405195a6749672a5825491545042a7917691a96195614251312082a62165 box36647_5_gram381_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x87323240431040a8a08480738742a0427042749642969276a475a76592a47691a475a7659154715474529561405195a6749672a5825491545042 box36647_5_gram381_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x87323240431040a8a08480738742a0427042749642969276a475a76592a47691a475a765915471547452 box36647_5_gram381_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x87323240431040a8a08480738742a0427042749642969276a475 box36647_5_gram381_run32_eq (box36647_5_gram381_run40_eq)))))

def box36647_5_gram381 : Tree 11 := .close 45 0x87323240431040a8a08480738742a0427042749642969276a475a76592a47691a475a7659154715474529561405195a6749672a5825491545042a7917691a96195614251312082a6216576946184865491547154a05274515041
private theorem box36647_5_gram381_checked : box36647_5_gram381.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram379_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram381_run (by decide +kernel)

def box36647_5_gram379 : Tree 11 := .split 40 0x9154956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a69154a961956195a66184a96181a991546152a96142a621a6a2656184956486546152 4 5 (132957403678015) box36647_5_gram380 box36647_5_gram381
private theorem box36647_5_gram379_checked : box36647_5_gram379.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram371_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram379_run box36647_5_gram379_left_eq box36647_5_gram379_right_eq box36647_5_gram380_checked box36647_5_gram381_checked

def box36647_5_gram371 : Tree 11 := .split 9 0x21a6615221a6618481a9a9649864a4968694 5 6 (69117883029706) box36647_5_gram372 box36647_5_gram379
private theorem box36647_5_gram371_checked : box36647_5_gram371.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram370_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram371_run box36647_5_gram371_left_eq box36647_5_gram371_right_eq box36647_5_gram372_checked box36647_5_gram379_checked

private def box36647_5_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram370_right.bind (run row36647Orientation.signs 4 0x21a66194a9649864))).map Grid.toRows)
private def box36647_5_gram382_run0 : Option (Grid 11) := box36647_5_gram382_run0Rows.map Grid.ofRows
private theorem box36647_5_gram382_run0_eq : (box36647_5_gram370_right.bind (run row36647Orientation.signs 4 0x21a66194a9649864)) = box36647_5_gram382_run0 := by decide +kernel

private theorem box36647_5_gram382_run : box36647_5_gram370_right.bind (run row36647Orientation.signs 4 0x21a66194a9649864) = box36647_5_gram382_run0 :=
  box36647_5_gram382_run0_eq

private def box36647_5_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram382_run0 0 0 5 6 (69117883029706) false).map Grid.toRows)
private def box36647_5_gram382_left : Option (Grid 11) := box36647_5_gram382_leftRows.map Grid.ofRows
private theorem box36647_5_gram382_left_eq : splitChild? row36647Orientation.signs box36647_5_gram382_run0 0 0 5 6 (69117883029706) false = box36647_5_gram382_left := by decide +kernel

private def box36647_5_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram382_run0 0 0 5 6 (69117883029706) true).map Grid.toRows)
private def box36647_5_gram382_right : Option (Grid 11) := box36647_5_gram382_rightRows.map Grid.ofRows
private theorem box36647_5_gram382_right_eq : splitChild? row36647Orientation.signs box36647_5_gram382_run0 0 0 5 6 (69117883029706) true = box36647_5_gram382_right := by decide +kernel

private def box36647_5_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram382_left.bind (run row36647Orientation.signs 8 0x654242512154425121a66184615281a94265a96442a6a465))).map Grid.toRows)
private def box36647_5_gram383_run0 : Option (Grid 11) := box36647_5_gram383_run0Rows.map Grid.ofRows
private theorem box36647_5_gram383_run0_eq : (box36647_5_gram382_left.bind (run row36647Orientation.signs 8 0x654242512154425121a66184615281a94265a96442a6a465)) = box36647_5_gram383_run0 := by decide +kernel

private def box36647_5_gram383_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram383_run0.bind (run row36647Orientation.signs 4 0x6542425121544251))).map Grid.toRows)
private def box36647_5_gram383_run8 : Option (Grid 11) := box36647_5_gram383_run8Rows.map Grid.ofRows
private theorem box36647_5_gram383_run8_eq : (box36647_5_gram383_run0.bind (run row36647Orientation.signs 4 0x6542425121544251)) = box36647_5_gram383_run8 := by decide +kernel

private theorem box36647_5_gram383_run : box36647_5_gram382_left.bind (run row36647Orientation.signs 12 0x654242512154425121a66184615281a94265a96442a6a465) = box36647_5_gram383_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x654242512154425121a66184615281a94265a96442a6a465 box36647_5_gram383_run0_eq (box36647_5_gram383_run8_eq)

def box36647_5_gram383 : Tree 11 := .close 12 0x654242512154425121a66184615281a94265a96442a6a465
private theorem box36647_5_gram383_checked : box36647_5_gram383.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram382_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram383_run (by decide +kernel)

private def box36647_5_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram382_right.bind (run row36647Orientation.signs 8 0x51646154546264526152654242514296219691a461849264425181a986a492a42154a462a452a961425121a661949164615221a6618481a9a9619154615242a621a6a2659864956486546152))).map Grid.toRows)
private def box36647_5_gram384_run0 : Option (Grid 11) := box36647_5_gram384_run0Rows.map Grid.ofRows
private theorem box36647_5_gram384_run0_eq : (box36647_5_gram382_right.bind (run row36647Orientation.signs 8 0x51646154546264526152654242514296219691a461849264425181a986a492a42154a462a452a961425121a661949164615221a6618481a9a9619154615242a621a6a2659864956486546152)) = box36647_5_gram384_run0 := by decide +kernel

private def box36647_5_gram384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram384_run0.bind (run row36647Orientation.signs 8 0x51646154546264526152654242514296219691a461849264425181a986a492a42154a462a452a961425121a661949164615221a6618481a9a9619154))).map Grid.toRows)
private def box36647_5_gram384_run8 : Option (Grid 11) := box36647_5_gram384_run8Rows.map Grid.ofRows
private theorem box36647_5_gram384_run8_eq : (box36647_5_gram384_run0.bind (run row36647Orientation.signs 8 0x51646154546264526152654242514296219691a461849264425181a986a492a42154a462a452a961425121a661949164615221a6618481a9a9619154)) = box36647_5_gram384_run8 := by decide +kernel

private def box36647_5_gram384_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram384_run8.bind (run row36647Orientation.signs 8 0x51646154546264526152654242514296219691a461849264425181a986a492a42154a462a452a961425121a6))).map Grid.toRows)
private def box36647_5_gram384_run16 : Option (Grid 11) := box36647_5_gram384_run16Rows.map Grid.ofRows
private theorem box36647_5_gram384_run16_eq : (box36647_5_gram384_run8.bind (run row36647Orientation.signs 8 0x51646154546264526152654242514296219691a461849264425181a986a492a42154a462a452a961425121a6)) = box36647_5_gram384_run16 := by decide +kernel

private def box36647_5_gram384_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram384_run16.bind (run row36647Orientation.signs 8 0x51646154546264526152654242514296219691a461849264425181a9))).map Grid.toRows)
private def box36647_5_gram384_run24 : Option (Grid 11) := box36647_5_gram384_run24Rows.map Grid.ofRows
private theorem box36647_5_gram384_run24_eq : (box36647_5_gram384_run16.bind (run row36647Orientation.signs 8 0x51646154546264526152654242514296219691a461849264425181a9)) = box36647_5_gram384_run24 := by decide +kernel

private def box36647_5_gram384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram384_run24.bind (run row36647Orientation.signs 6 0x516461545462645261526542))).map Grid.toRows)
private def box36647_5_gram384_run32 : Option (Grid 11) := box36647_5_gram384_run32Rows.map Grid.ofRows
private theorem box36647_5_gram384_run32_eq : (box36647_5_gram384_run24.bind (run row36647Orientation.signs 6 0x516461545462645261526542)) = box36647_5_gram384_run32 := by decide +kernel

private theorem box36647_5_gram384_run : box36647_5_gram382_right.bind (run row36647Orientation.signs 38 0x51646154546264526152654242514296219691a461849264425181a986a492a42154a462a452a961425121a661949164615221a6618481a9a9619154615242a621a6a2659864956486546152) = box36647_5_gram384_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x51646154546264526152654242514296219691a461849264425181a986a492a42154a462a452a961425121a661949164615221a6618481a9a9619154615242a621a6a2659864956486546152 box36647_5_gram384_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x51646154546264526152654242514296219691a461849264425181a986a492a42154a462a452a961425121a661949164615221a6618481a9a9619154 box36647_5_gram384_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x51646154546264526152654242514296219691a461849264425181a986a492a42154a462a452a961425121a6 box36647_5_gram384_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x51646154546264526152654242514296219691a461849264425181a9 box36647_5_gram384_run24_eq (box36647_5_gram384_run32_eq))))

def box36647_5_gram384 : Tree 11 := .close 38 0x51646154546264526152654242514296219691a461849264425181a986a492a42154a462a452a961425121a661949164615221a6618481a9a9619154615242a621a6a2659864956486546152
private theorem box36647_5_gram384_checked : box36647_5_gram384.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram382_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram384_run (by decide +kernel)

def box36647_5_gram382 : Tree 11 := .split 4 0x21a66194a9649864 5 6 (69117883029706) box36647_5_gram383 box36647_5_gram384
private theorem box36647_5_gram382_checked : box36647_5_gram382.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram370_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram382_run box36647_5_gram382_left_eq box36647_5_gram382_right_eq box36647_5_gram383_checked box36647_5_gram384_checked

def box36647_5_gram370 : Tree 11 := .split 3 0x9154a4517451 4 6 (-171261116067001) box36647_5_gram371 box36647_5_gram382
theorem box36647_5_gram370_checked : box36647_5_gram370.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram348_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram370_run box36647_5_gram370_left_eq box36647_5_gram370_right_eq box36647_5_gram371_checked box36647_5_gram382_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
