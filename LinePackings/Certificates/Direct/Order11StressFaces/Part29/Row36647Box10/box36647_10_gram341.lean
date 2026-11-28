module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box10.Bounds

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_10_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram340_left.bind (run row36647Orientation.signs 2 0x40519154))).map Grid.toRows)
private def box36647_10_gram341_run0 : Option (Grid 11) := box36647_10_gram341_run0Rows.map Grid.ofRows
private theorem box36647_10_gram341_run0_eq : (box36647_10_gram340_left.bind (run row36647Orientation.signs 2 0x40519154)) = box36647_10_gram341_run0 := by decide +kernel

private theorem box36647_10_gram341_run : box36647_10_gram340_left.bind (run row36647Orientation.signs 2 0x40519154) = box36647_10_gram341_run0 :=
  box36647_10_gram341_run0_eq

private def box36647_10_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram341_run0 0 0 4 6 (-173895602054987) false).map Grid.toRows)
private def box36647_10_gram341_left : Option (Grid 11) := box36647_10_gram341_leftRows.map Grid.ofRows
private theorem box36647_10_gram341_left_eq : splitChild? row36647Orientation.signs box36647_10_gram341_run0 0 0 4 6 (-173895602054987) false = box36647_10_gram341_left := by decide +kernel

private def box36647_10_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram341_run0 0 0 4 6 (-173895602054987) true).map Grid.toRows)
private def box36647_10_gram341_right : Option (Grid 11) := box36647_10_gram341_rightRows.map Grid.ofRows
private theorem box36647_10_gram341_right_eq : splitChild? row36647Orientation.signs box36647_10_gram341_run0 0 0 4 6 (-173895602054987) true = box36647_10_gram341_right := by decide +kernel

private def box36647_10_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram341_left.bind (run row36647Orientation.signs 8 0x8230a964985485a6a496749642968694619498649564))).map Grid.toRows)
private def box36647_10_gram342_run0 : Option (Grid 11) := box36647_10_gram342_run0Rows.map Grid.ofRows
private theorem box36647_10_gram342_run0_eq : (box36647_10_gram341_left.bind (run row36647Orientation.signs 8 0x8230a964985485a6a496749642968694619498649564)) = box36647_10_gram342_run0 := by decide +kernel

private def box36647_10_gram342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram342_run0.bind (run row36647Orientation.signs 3 0x8230a9649854))).map Grid.toRows)
private def box36647_10_gram342_run8 : Option (Grid 11) := box36647_10_gram342_run8Rows.map Grid.ofRows
private theorem box36647_10_gram342_run8_eq : (box36647_10_gram342_run0.bind (run row36647Orientation.signs 3 0x8230a9649854)) = box36647_10_gram342_run8 := by decide +kernel

private theorem box36647_10_gram342_run : box36647_10_gram341_left.bind (run row36647Orientation.signs 11 0x8230a964985485a6a496749642968694619498649564) = box36647_10_gram342_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x8230a964985485a6a496749642968694619498649564 box36647_10_gram342_run0_eq (box36647_10_gram342_run8_eq)

private def box36647_10_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram342_run8 0 0 5 6 (186420925855643) false).map Grid.toRows)
private def box36647_10_gram342_left : Option (Grid 11) := box36647_10_gram342_leftRows.map Grid.ofRows
private theorem box36647_10_gram342_left_eq : splitChild? row36647Orientation.signs box36647_10_gram342_run8 0 0 5 6 (186420925855643) false = box36647_10_gram342_left := by decide +kernel

private def box36647_10_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram342_run8 0 0 5 6 (186420925855643) true).map Grid.toRows)
private def box36647_10_gram342_right : Option (Grid 11) := box36647_10_gram342_rightRows.map Grid.ofRows
private theorem box36647_10_gram342_right_eq : splitChild? row36647Orientation.signs box36647_10_gram342_run8 0 0 5 6 (186420925855643) true = box36647_10_gram342_right := by decide +kernel

private def box36647_10_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram342_left.bind (run row36647Orientation.signs 8 0x85a692a676a5a75282a5a7657465a265))).map Grid.toRows)
private def box36647_10_gram343_run0 : Option (Grid 11) := box36647_10_gram343_run0Rows.map Grid.ofRows
private theorem box36647_10_gram343_run0_eq : (box36647_10_gram342_left.bind (run row36647Orientation.signs 8 0x85a692a676a5a75282a5a7657465a265)) = box36647_10_gram343_run0 := by decide +kernel

private theorem box36647_10_gram343_run : box36647_10_gram342_left.bind (run row36647Orientation.signs 8 0x85a692a676a5a75282a5a7657465a265) = box36647_10_gram343_run0 :=
  box36647_10_gram343_run0_eq

private def box36647_10_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram343_run0 0 0 4 5 (11066392646450) false).map Grid.toRows)
private def box36647_10_gram343_left : Option (Grid 11) := box36647_10_gram343_leftRows.map Grid.ofRows
private theorem box36647_10_gram343_left_eq : splitChild? row36647Orientation.signs box36647_10_gram343_run0 0 0 4 5 (11066392646450) false = box36647_10_gram343_left := by decide +kernel

private def box36647_10_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram343_run0 0 0 4 5 (11066392646450) true).map Grid.toRows)
private def box36647_10_gram343_right : Option (Grid 11) := box36647_10_gram343_rightRows.map Grid.ofRows
private theorem box36647_10_gram343_right_eq : splitChild? row36647Orientation.signs box36647_10_gram343_run0 0 0 4 5 (11066392646450) true = box36647_10_gram343_right := by decide +kernel

private def box36647_10_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram343_left.bind (run row36647Orientation.signs 8 0x405180959054506260524051904185a6427686a5a175a465956498548154715450626052a4515041))).map Grid.toRows)
private def box36647_10_gram344_run0 : Option (Grid 11) := box36647_10_gram344_run0Rows.map Grid.ofRows
private theorem box36647_10_gram344_run0_eq : (box36647_10_gram343_left.bind (run row36647Orientation.signs 8 0x405180959054506260524051904185a6427686a5a175a465956498548154715450626052a4515041)) = box36647_10_gram344_run0 := by decide +kernel

private def box36647_10_gram344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram344_run0.bind (run row36647Orientation.signs 8 0x405180959054506260524051904185a6427686a5a175a465))).map Grid.toRows)
private def box36647_10_gram344_run8 : Option (Grid 11) := box36647_10_gram344_run8Rows.map Grid.ofRows
private theorem box36647_10_gram344_run8_eq : (box36647_10_gram344_run0.bind (run row36647Orientation.signs 8 0x405180959054506260524051904185a6427686a5a175a465)) = box36647_10_gram344_run8 := by decide +kernel

private def box36647_10_gram344_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram344_run8.bind (run row36647Orientation.signs 4 0x4051809590545062))).map Grid.toRows)
private def box36647_10_gram344_run16 : Option (Grid 11) := box36647_10_gram344_run16Rows.map Grid.ofRows
private theorem box36647_10_gram344_run16_eq : (box36647_10_gram344_run8.bind (run row36647Orientation.signs 4 0x4051809590545062)) = box36647_10_gram344_run16 := by decide +kernel

private theorem box36647_10_gram344_run : box36647_10_gram343_left.bind (run row36647Orientation.signs 20 0x405180959054506260524051904185a6427686a5a175a465956498548154715450626052a4515041) = box36647_10_gram344_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x405180959054506260524051904185a6427686a5a175a465956498548154715450626052a4515041 box36647_10_gram344_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x405180959054506260524051904185a6427686a5a175a465 box36647_10_gram344_run8_eq (box36647_10_gram344_run16_eq))

private def box36647_10_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram344_run16 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram344_left : Option (Grid 11) := box36647_10_gram344_leftRows.map Grid.ofRows
private theorem box36647_10_gram344_left_eq : splitChild? row36647Orientation.signs box36647_10_gram344_run16 0 0 4 6 (-186420925855644) false = box36647_10_gram344_left := by decide +kernel

private def box36647_10_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram344_run16 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram344_right : Option (Grid 11) := box36647_10_gram344_rightRows.map Grid.ofRows
private theorem box36647_10_gram344_right_eq : splitChild? row36647Orientation.signs box36647_10_gram344_run16 0 0 4 6 (-186420925855644) true = box36647_10_gram344_right := by decide +kernel

private def box36647_10_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram344_left.bind (run row36647Orientation.signs 8 0xa982821082a981a621768095619498549254915485a98694a9649564))).map Grid.toRows)
private def box36647_10_gram345_run0 : Option (Grid 11) := box36647_10_gram345_run0Rows.map Grid.ofRows
private theorem box36647_10_gram345_run0_eq : (box36647_10_gram344_left.bind (run row36647Orientation.signs 8 0xa982821082a981a621768095619498549254915485a98694a9649564)) = box36647_10_gram345_run0 := by decide +kernel

private def box36647_10_gram345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram345_run0.bind (run row36647Orientation.signs 6 0xa982821082a981a621768095))).map Grid.toRows)
private def box36647_10_gram345_run8 : Option (Grid 11) := box36647_10_gram345_run8Rows.map Grid.ofRows
private theorem box36647_10_gram345_run8_eq : (box36647_10_gram345_run0.bind (run row36647Orientation.signs 6 0xa982821082a981a621768095)) = box36647_10_gram345_run8 := by decide +kernel

private theorem box36647_10_gram345_run : box36647_10_gram344_left.bind (run row36647Orientation.signs 14 0xa982821082a981a621768095619498549254915485a98694a9649564) = box36647_10_gram345_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0xa982821082a981a621768095619498549254915485a98694a9649564 box36647_10_gram345_run0_eq (box36647_10_gram345_run8_eq)

def box36647_10_gram345 : Tree 11 := .close 14 0xa982821082a981a621768095619498549254915485a98694a9649564
private theorem box36647_10_gram345_checked : box36647_10_gram345.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram344_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram345_run (by decide +kernel)

private def box36647_10_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram344_right.bind (run row36647Orientation.signs 8 0x905490734073706374a293a243a2a982a48270829372637260528742873263a132a1a321328032703160821082a992a842a8509881a6317686a5638498548754865480544382637285427061821085a982a943a881a6217686946194a96498549154805485a97496a4654265a9649564))).map Grid.toRows)
private def box36647_10_gram346_run0 : Option (Grid 11) := box36647_10_gram346_run0Rows.map Grid.ofRows
private theorem box36647_10_gram346_run0_eq : (box36647_10_gram344_right.bind (run row36647Orientation.signs 8 0x905490734073706374a293a243a2a982a48270829372637260528742873263a132a1a321328032703160821082a992a842a8509881a6317686a5638498548754865480544382637285427061821085a982a943a881a6217686946194a96498549154805485a97496a4654265a9649564)) = box36647_10_gram346_run0 := by decide +kernel

private def box36647_10_gram346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram346_run0.bind (run row36647Orientation.signs 8 0x905490734073706374a293a243a2a982a48270829372637260528742873263a132a1a321328032703160821082a992a842a8509881a6317686a5638498548754865480544382637285427061821085a982a943a881a6217686946194a9649854))).map Grid.toRows)
private def box36647_10_gram346_run8 : Option (Grid 11) := box36647_10_gram346_run8Rows.map Grid.ofRows
private theorem box36647_10_gram346_run8_eq : (box36647_10_gram346_run0.bind (run row36647Orientation.signs 8 0x905490734073706374a293a243a2a982a48270829372637260528742873263a132a1a321328032703160821082a992a842a8509881a6317686a5638498548754865480544382637285427061821085a982a943a881a6217686946194a9649854)) = box36647_10_gram346_run8 := by decide +kernel

private def box36647_10_gram346_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram346_run8.bind (run row36647Orientation.signs 8 0x905490734073706374a293a243a2a982a48270829372637260528742873263a132a1a321328032703160821082a992a842a8509881a6317686a5638498548754865480544382637285427061821085a9))).map Grid.toRows)
private def box36647_10_gram346_run16 : Option (Grid 11) := box36647_10_gram346_run16Rows.map Grid.ofRows
private theorem box36647_10_gram346_run16_eq : (box36647_10_gram346_run8.bind (run row36647Orientation.signs 8 0x905490734073706374a293a243a2a982a48270829372637260528742873263a132a1a321328032703160821082a992a842a8509881a6317686a5638498548754865480544382637285427061821085a9)) = box36647_10_gram346_run16 := by decide +kernel

private def box36647_10_gram346_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram346_run16.bind (run row36647Orientation.signs 8 0x905490734073706374a293a243a2a982a48270829372637260528742873263a132a1a321328032703160821082a992a842a8509881a6317686a5638498548754))).map Grid.toRows)
private def box36647_10_gram346_run24 : Option (Grid 11) := box36647_10_gram346_run24Rows.map Grid.ofRows
private theorem box36647_10_gram346_run24_eq : (box36647_10_gram346_run16.bind (run row36647Orientation.signs 8 0x905490734073706374a293a243a2a982a48270829372637260528742873263a132a1a321328032703160821082a992a842a8509881a6317686a5638498548754)) = box36647_10_gram346_run24 := by decide +kernel

private def box36647_10_gram346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram346_run24.bind (run row36647Orientation.signs 8 0x905490734073706374a293a243a2a982a48270829372637260528742873263a132a1a321328032703160821082a992a8))).map Grid.toRows)
private def box36647_10_gram346_run32 : Option (Grid 11) := box36647_10_gram346_run32Rows.map Grid.ofRows
private theorem box36647_10_gram346_run32_eq : (box36647_10_gram346_run24.bind (run row36647Orientation.signs 8 0x905490734073706374a293a243a2a982a48270829372637260528742873263a132a1a321328032703160821082a992a8)) = box36647_10_gram346_run32 := by decide +kernel

private def box36647_10_gram346_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram346_run32.bind (run row36647Orientation.signs 8 0x905490734073706374a293a243a2a982a48270829372637260528742873263a1))).map Grid.toRows)
private def box36647_10_gram346_run40 : Option (Grid 11) := box36647_10_gram346_run40Rows.map Grid.ofRows
private theorem box36647_10_gram346_run40_eq : (box36647_10_gram346_run32.bind (run row36647Orientation.signs 8 0x905490734073706374a293a243a2a982a48270829372637260528742873263a1)) = box36647_10_gram346_run40 := by decide +kernel

private def box36647_10_gram346_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram346_run40.bind (run row36647Orientation.signs 8 0x905490734073706374a293a243a2a982))).map Grid.toRows)
private def box36647_10_gram346_run48 : Option (Grid 11) := box36647_10_gram346_run48Rows.map Grid.ofRows
private theorem box36647_10_gram346_run48_eq : (box36647_10_gram346_run40.bind (run row36647Orientation.signs 8 0x905490734073706374a293a243a2a982)) = box36647_10_gram346_run48 := by decide +kernel

private theorem box36647_10_gram346_run : box36647_10_gram344_right.bind (run row36647Orientation.signs 56 0x905490734073706374a293a243a2a982a48270829372637260528742873263a132a1a321328032703160821082a992a842a8509881a6317686a5638498548754865480544382637285427061821085a982a943a881a6217686946194a96498549154805485a97496a4654265a9649564) = box36647_10_gram346_run48 :=
  run_from_eq row36647Orientation.signs 8 48 0x905490734073706374a293a243a2a982a48270829372637260528742873263a132a1a321328032703160821082a992a842a8509881a6317686a5638498548754865480544382637285427061821085a982a943a881a6217686946194a96498549154805485a97496a4654265a9649564 box36647_10_gram346_run0_eq (run_from_eq row36647Orientation.signs 8 40 0x905490734073706374a293a243a2a982a48270829372637260528742873263a132a1a321328032703160821082a992a842a8509881a6317686a5638498548754865480544382637285427061821085a982a943a881a6217686946194a9649854 box36647_10_gram346_run8_eq (run_from_eq row36647Orientation.signs 8 32 0x905490734073706374a293a243a2a982a48270829372637260528742873263a132a1a321328032703160821082a992a842a8509881a6317686a5638498548754865480544382637285427061821085a9 box36647_10_gram346_run16_eq (run_from_eq row36647Orientation.signs 8 24 0x905490734073706374a293a243a2a982a48270829372637260528742873263a132a1a321328032703160821082a992a842a8509881a6317686a5638498548754 box36647_10_gram346_run24_eq (run_from_eq row36647Orientation.signs 8 16 0x905490734073706374a293a243a2a982a48270829372637260528742873263a132a1a321328032703160821082a992a8 box36647_10_gram346_run32_eq (run_from_eq row36647Orientation.signs 8 8 0x905490734073706374a293a243a2a982a48270829372637260528742873263a1 box36647_10_gram346_run40_eq (box36647_10_gram346_run48_eq))))))

def box36647_10_gram346 : Tree 11 := .close 56 0x905490734073706374a293a243a2a982a48270829372637260528742873263a132a1a321328032703160821082a992a842a8509881a6317686a5638498548754865480544382637285427061821085a982a943a881a6217686946194a96498549154805485a97496a4654265a9649564
private theorem box36647_10_gram346_checked : box36647_10_gram346.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram344_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram346_run (by decide +kernel)

def box36647_10_gram344 : Tree 11 := .split 20 0x405180959054506260524051904185a6427686a5a175a465956498548154715450626052a4515041 4 6 (-186420925855644) box36647_10_gram345 box36647_10_gram346
private theorem box36647_10_gram344_checked : box36647_10_gram344.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram343_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram344_run box36647_10_gram344_left_eq box36647_10_gram344_right_eq box36647_10_gram345_checked box36647_10_gram346_checked

private def box36647_10_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram343_right.bind (run row36647Orientation.signs 8 0x9254637250626052904142969154a475956442515041))).map Grid.toRows)
private def box36647_10_gram347_run0 : Option (Grid 11) := box36647_10_gram347_run0Rows.map Grid.ofRows
private theorem box36647_10_gram347_run0_eq : (box36647_10_gram343_right.bind (run row36647Orientation.signs 8 0x9254637250626052904142969154a475956442515041)) = box36647_10_gram347_run0 := by decide +kernel

private def box36647_10_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram347_run0.bind (run row36647Orientation.signs 3 0x925463725062))).map Grid.toRows)
private def box36647_10_gram347_run8 : Option (Grid 11) := box36647_10_gram347_run8Rows.map Grid.ofRows
private theorem box36647_10_gram347_run8_eq : (box36647_10_gram347_run0.bind (run row36647Orientation.signs 3 0x925463725062)) = box36647_10_gram347_run8 := by decide +kernel

private theorem box36647_10_gram347_run : box36647_10_gram343_right.bind (run row36647Orientation.signs 11 0x9254637250626052904142969154a475956442515041) = box36647_10_gram347_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x9254637250626052904142969154a475956442515041 box36647_10_gram347_run0_eq (box36647_10_gram347_run8_eq)

private def box36647_10_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram347_run8 0 0 4 6 (-186420925855644) false).map Grid.toRows)
private def box36647_10_gram347_left : Option (Grid 11) := box36647_10_gram347_leftRows.map Grid.ofRows
private theorem box36647_10_gram347_left_eq : splitChild? row36647Orientation.signs box36647_10_gram347_run8 0 0 4 6 (-186420925855644) false = box36647_10_gram347_left := by decide +kernel

private def box36647_10_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram347_run8 0 0 4 6 (-186420925855644) true).map Grid.toRows)
private def box36647_10_gram347_right : Option (Grid 11) := box36647_10_gram347_rightRows.map Grid.ofRows
private theorem box36647_10_gram347_right_eq : splitChild? row36647Orientation.signs box36647_10_gram347_run8 0 0 4 6 (-186420925855644) true = box36647_10_gram347_right := by decide +kernel

private def box36647_10_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram347_left.bind (run row36647Orientation.signs 8 0xa92090a8a0988095908598549254a083a342a9619051a321327085a943a8429631768095a47561949854925491549054a06250626052a961506190517041a32185a67496429631762176a46542657165869461949564))).map Grid.toRows)
private def box36647_10_gram348_run0 : Option (Grid 11) := box36647_10_gram348_run0Rows.map Grid.ofRows
private theorem box36647_10_gram348_run0_eq : (box36647_10_gram347_left.bind (run row36647Orientation.signs 8 0xa92090a8a0988095908598549254a083a342a9619051a321327085a943a8429631768095a47561949854925491549054a06250626052a961506190517041a32185a67496429631762176a46542657165869461949564)) = box36647_10_gram348_run0 := by decide +kernel

private def box36647_10_gram348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram348_run0.bind (run row36647Orientation.signs 8 0xa92090a8a0988095908598549254a083a342a9619051a321327085a943a8429631768095a47561949854925491549054a06250626052a961506190517041a32185a674964296))).map Grid.toRows)
private def box36647_10_gram348_run8 : Option (Grid 11) := box36647_10_gram348_run8Rows.map Grid.ofRows
private theorem box36647_10_gram348_run8_eq : (box36647_10_gram348_run0.bind (run row36647Orientation.signs 8 0xa92090a8a0988095908598549254a083a342a9619051a321327085a943a8429631768095a47561949854925491549054a06250626052a961506190517041a32185a674964296)) = box36647_10_gram348_run8 := by decide +kernel

private def box36647_10_gram348_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram348_run8.bind (run row36647Orientation.signs 8 0xa92090a8a0988095908598549254a083a342a9619051a321327085a943a8429631768095a47561949854925491549054a06250626052))).map Grid.toRows)
private def box36647_10_gram348_run16 : Option (Grid 11) := box36647_10_gram348_run16Rows.map Grid.ofRows
private theorem box36647_10_gram348_run16_eq : (box36647_10_gram348_run8.bind (run row36647Orientation.signs 8 0xa92090a8a0988095908598549254a083a342a9619051a321327085a943a8429631768095a47561949854925491549054a06250626052)) = box36647_10_gram348_run16 := by decide +kernel

private def box36647_10_gram348_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram348_run16.bind (run row36647Orientation.signs 8 0xa92090a8a0988095908598549254a083a342a9619051a321327085a943a8429631768095a475))).map Grid.toRows)
private def box36647_10_gram348_run24 : Option (Grid 11) := box36647_10_gram348_run24Rows.map Grid.ofRows
private theorem box36647_10_gram348_run24_eq : (box36647_10_gram348_run16.bind (run row36647Orientation.signs 8 0xa92090a8a0988095908598549254a083a342a9619051a321327085a943a8429631768095a475)) = box36647_10_gram348_run24 := by decide +kernel

private def box36647_10_gram348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram348_run24.bind (run row36647Orientation.signs 8 0xa92090a8a0988095908598549254a083a342a9619051))).map Grid.toRows)
private def box36647_10_gram348_run32 : Option (Grid 11) := box36647_10_gram348_run32Rows.map Grid.ofRows
private theorem box36647_10_gram348_run32_eq : (box36647_10_gram348_run24.bind (run row36647Orientation.signs 8 0xa92090a8a0988095908598549254a083a342a9619051)) = box36647_10_gram348_run32 := by decide +kernel

private def box36647_10_gram348_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram348_run32.bind (run row36647Orientation.signs 3 0xa92090a8a098))).map Grid.toRows)
private def box36647_10_gram348_run40 : Option (Grid 11) := box36647_10_gram348_run40Rows.map Grid.ofRows
private theorem box36647_10_gram348_run40_eq : (box36647_10_gram348_run32.bind (run row36647Orientation.signs 3 0xa92090a8a098)) = box36647_10_gram348_run40 := by decide +kernel

private theorem box36647_10_gram348_run : box36647_10_gram347_left.bind (run row36647Orientation.signs 43 0xa92090a8a0988095908598549254a083a342a9619051a321327085a943a8429631768095a47561949854925491549054a06250626052a961506190517041a32185a67496429631762176a46542657165869461949564) = box36647_10_gram348_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0xa92090a8a0988095908598549254a083a342a9619051a321327085a943a8429631768095a47561949854925491549054a06250626052a961506190517041a32185a67496429631762176a46542657165869461949564 box36647_10_gram348_run0_eq (run_from_eq row36647Orientation.signs 8 27 0xa92090a8a0988095908598549254a083a342a9619051a321327085a943a8429631768095a47561949854925491549054a06250626052a961506190517041a32185a674964296 box36647_10_gram348_run8_eq (run_from_eq row36647Orientation.signs 8 19 0xa92090a8a0988095908598549254a083a342a9619051a321327085a943a8429631768095a47561949854925491549054a06250626052 box36647_10_gram348_run16_eq (run_from_eq row36647Orientation.signs 8 11 0xa92090a8a0988095908598549254a083a342a9619051a321327085a943a8429631768095a475 box36647_10_gram348_run24_eq (run_from_eq row36647Orientation.signs 8 3 0xa92090a8a0988095908598549254a083a342a9619051 box36647_10_gram348_run32_eq (box36647_10_gram348_run40_eq)))))

def box36647_10_gram348 : Tree 11 := .close 43 0xa92090a8a0988095908598549254a083a342a9619051a321327085a943a8429631768095a47561949854925491549054a06250626052a961506190517041a32185a67496429631762176a46542657165869461949564
private theorem box36647_10_gram348_checked : box36647_10_gram348.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram347_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram348_run (by decide +kernel)

private def box36647_10_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram347_right.bind (run row36647Orientation.signs 8 0x85a94296a96121768095619498549154905185a9a96495646154))).map Grid.toRows)
private def box36647_10_gram349_run0 : Option (Grid 11) := box36647_10_gram349_run0Rows.map Grid.ofRows
private theorem box36647_10_gram349_run0_eq : (box36647_10_gram347_right.bind (run row36647Orientation.signs 8 0x85a94296a96121768095619498549154905185a9a96495646154)) = box36647_10_gram349_run0 := by decide +kernel

private def box36647_10_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram349_run0.bind (run row36647Orientation.signs 5 0x85a94296a96121768095))).map Grid.toRows)
private def box36647_10_gram349_run8 : Option (Grid 11) := box36647_10_gram349_run8Rows.map Grid.ofRows
private theorem box36647_10_gram349_run8_eq : (box36647_10_gram349_run0.bind (run row36647Orientation.signs 5 0x85a94296a96121768095)) = box36647_10_gram349_run8 := by decide +kernel

private theorem box36647_10_gram349_run : box36647_10_gram347_right.bind (run row36647Orientation.signs 13 0x85a94296a96121768095619498549154905185a9a96495646154) = box36647_10_gram349_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x85a94296a96121768095619498549154905185a9a96495646154 box36647_10_gram349_run0_eq (box36647_10_gram349_run8_eq)

private def box36647_10_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram349_run8 0 0 4 5 (17329054546778) false).map Grid.toRows)
private def box36647_10_gram349_left : Option (Grid 11) := box36647_10_gram349_leftRows.map Grid.ofRows
private theorem box36647_10_gram349_left_eq : splitChild? row36647Orientation.signs box36647_10_gram349_run8 0 0 4 5 (17329054546778) false = box36647_10_gram349_left := by decide +kernel

private def box36647_10_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram349_run8 0 0 4 5 (17329054546778) true).map Grid.toRows)
private def box36647_10_gram349_right : Option (Grid 11) := box36647_10_gram349_rightRows.map Grid.ofRows
private theorem box36647_10_gram349_right_eq : splitChild? row36647Orientation.signs box36647_10_gram349_run8 0 0 4 5 (17329054546778) true = box36647_10_gram349_right := by decide +kernel

private def box36647_10_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram349_left.bind (run row36647Orientation.signs 8 0x508480545042408185418120821082a94296819521656194985492549154815480545062605242514051))).map Grid.toRows)
private def box36647_10_gram350_run0 : Option (Grid 11) := box36647_10_gram350_run0Rows.map Grid.ofRows
private theorem box36647_10_gram350_run0_eq : (box36647_10_gram349_left.bind (run row36647Orientation.signs 8 0x508480545042408185418120821082a94296819521656194985492549154815480545062605242514051)) = box36647_10_gram350_run0 := by decide +kernel

private def box36647_10_gram350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram350_run0.bind (run row36647Orientation.signs 8 0x508480545042408185418120821082a942968195216561949854))).map Grid.toRows)
private def box36647_10_gram350_run8 : Option (Grid 11) := box36647_10_gram350_run8Rows.map Grid.ofRows
private theorem box36647_10_gram350_run8_eq : (box36647_10_gram350_run0.bind (run row36647Orientation.signs 8 0x508480545042408185418120821082a942968195216561949854)) = box36647_10_gram350_run8 := by decide +kernel

private def box36647_10_gram350_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram350_run8.bind (run row36647Orientation.signs 5 0x50848054504240818541))).map Grid.toRows)
private def box36647_10_gram350_run16 : Option (Grid 11) := box36647_10_gram350_run16Rows.map Grid.ofRows
private theorem box36647_10_gram350_run16_eq : (box36647_10_gram350_run8.bind (run row36647Orientation.signs 5 0x50848054504240818541)) = box36647_10_gram350_run16 := by decide +kernel

private theorem box36647_10_gram350_run : box36647_10_gram349_left.bind (run row36647Orientation.signs 21 0x508480545042408185418120821082a94296819521656194985492549154815480545062605242514051) = box36647_10_gram350_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x508480545042408185418120821082a94296819521656194985492549154815480545062605242514051 box36647_10_gram350_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x508480545042408185418120821082a942968195216561949854 box36647_10_gram350_run8_eq (box36647_10_gram350_run16_eq))

def box36647_10_gram350 : Tree 11 := .close 21 0x508480545042408185418120821082a94296819521656194985492549154815480545062605242514051
private theorem box36647_10_gram350_checked : box36647_10_gram350.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram349_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram350_run (by decide +kernel)

private def box36647_10_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram349_right.bind (run row36647Orientation.signs 8 0x40a84085a065a0845084a052605250424081506140518041812085a982a9429681958095a46595649854925491548154615450626052425190515041))).map Grid.toRows)
private def box36647_10_gram351_run0 : Option (Grid 11) := box36647_10_gram351_run0Rows.map Grid.ofRows
private theorem box36647_10_gram351_run0_eq : (box36647_10_gram349_right.bind (run row36647Orientation.signs 8 0x40a84085a065a0845084a052605250424081506140518041812085a982a9429681958095a46595649854925491548154615450626052425190515041)) = box36647_10_gram351_run0 := by decide +kernel

private def box36647_10_gram351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram351_run0.bind (run row36647Orientation.signs 8 0x40a84085a065a0845084a052605250424081506140518041812085a982a9429681958095a465956498549254))).map Grid.toRows)
private def box36647_10_gram351_run8 : Option (Grid 11) := box36647_10_gram351_run8Rows.map Grid.ofRows
private theorem box36647_10_gram351_run8_eq : (box36647_10_gram351_run0.bind (run row36647Orientation.signs 8 0x40a84085a065a0845084a052605250424081506140518041812085a982a9429681958095a465956498549254)) = box36647_10_gram351_run8 := by decide +kernel

private def box36647_10_gram351_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram351_run8.bind (run row36647Orientation.signs 8 0x40a84085a065a0845084a052605250424081506140518041812085a9))).map Grid.toRows)
private def box36647_10_gram351_run16 : Option (Grid 11) := box36647_10_gram351_run16Rows.map Grid.ofRows
private theorem box36647_10_gram351_run16_eq : (box36647_10_gram351_run8.bind (run row36647Orientation.signs 8 0x40a84085a065a0845084a052605250424081506140518041812085a9)) = box36647_10_gram351_run16 := by decide +kernel

private def box36647_10_gram351_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram351_run16.bind (run row36647Orientation.signs 6 0x40a84085a065a0845084a052))).map Grid.toRows)
private def box36647_10_gram351_run24 : Option (Grid 11) := box36647_10_gram351_run24Rows.map Grid.ofRows
private theorem box36647_10_gram351_run24_eq : (box36647_10_gram351_run16.bind (run row36647Orientation.signs 6 0x40a84085a065a0845084a052)) = box36647_10_gram351_run24 := by decide +kernel

private theorem box36647_10_gram351_run : box36647_10_gram349_right.bind (run row36647Orientation.signs 30 0x40a84085a065a0845084a052605250424081506140518041812085a982a9429681958095a46595649854925491548154615450626052425190515041) = box36647_10_gram351_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x40a84085a065a0845084a052605250424081506140518041812085a982a9429681958095a46595649854925491548154615450626052425190515041 box36647_10_gram351_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x40a84085a065a0845084a052605250424081506140518041812085a982a9429681958095a465956498549254 box36647_10_gram351_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x40a84085a065a0845084a052605250424081506140518041812085a9 box36647_10_gram351_run16_eq (box36647_10_gram351_run24_eq)))

def box36647_10_gram351 : Tree 11 := .close 30 0x40a84085a065a0845084a052605250424081506140518041812085a982a9429681958095a46595649854925491548154615450626052425190515041
private theorem box36647_10_gram351_checked : box36647_10_gram351.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram349_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram351_run (by decide +kernel)

def box36647_10_gram349 : Tree 11 := .split 13 0x85a94296a96121768095619498549154905185a9a96495646154 4 5 (17329054546778) box36647_10_gram350 box36647_10_gram351
private theorem box36647_10_gram349_checked : box36647_10_gram349.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram347_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram349_run box36647_10_gram349_left_eq box36647_10_gram349_right_eq box36647_10_gram350_checked box36647_10_gram351_checked

def box36647_10_gram347 : Tree 11 := .split 11 0x9254637250626052904142969154a475956442515041 4 6 (-186420925855644) box36647_10_gram348 box36647_10_gram349
private theorem box36647_10_gram347_checked : box36647_10_gram347.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram343_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram347_run box36647_10_gram347_left_eq box36647_10_gram347_right_eq box36647_10_gram348_checked box36647_10_gram349_checked

def box36647_10_gram343 : Tree 11 := .split 8 0x85a692a676a5a75282a5a7657465a265 4 5 (11066392646450) box36647_10_gram344 box36647_10_gram347
private theorem box36647_10_gram343_checked : box36647_10_gram343.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram342_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram343_run box36647_10_gram343_left_eq box36647_10_gram343_right_eq box36647_10_gram344_checked box36647_10_gram347_checked

private def box36647_10_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram342_right.bind (run row36647Orientation.signs 8 0x9184817498a287a281a2a7828742823082a981a6749692764276807686a576a5a964a4726072a752874232a17041327082a985a6749642763176217686a576a582a572a56175a7657465a2654265716563727652))).map Grid.toRows)
private def box36647_10_gram352_run0 : Option (Grid 11) := box36647_10_gram352_run0Rows.map Grid.ofRows
private theorem box36647_10_gram352_run0_eq : (box36647_10_gram342_right.bind (run row36647Orientation.signs 8 0x9184817498a287a281a2a7828742823082a981a6749692764276807686a576a5a964a4726072a752874232a17041327082a985a6749642763176217686a576a582a572a56175a7657465a2654265716563727652)) = box36647_10_gram352_run0 := by decide +kernel

private def box36647_10_gram352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram352_run0.bind (run row36647Orientation.signs 8 0x9184817498a287a281a2a7828742823082a981a6749692764276807686a576a5a964a4726072a752874232a17041327082a985a6749642763176217686a576a582a572a5))).map Grid.toRows)
private def box36647_10_gram352_run8 : Option (Grid 11) := box36647_10_gram352_run8Rows.map Grid.ofRows
private theorem box36647_10_gram352_run8_eq : (box36647_10_gram352_run0.bind (run row36647Orientation.signs 8 0x9184817498a287a281a2a7828742823082a981a6749692764276807686a576a5a964a4726072a752874232a17041327082a985a6749642763176217686a576a582a572a5)) = box36647_10_gram352_run8 := by decide +kernel

private def box36647_10_gram352_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram352_run8.bind (run row36647Orientation.signs 8 0x9184817498a287a281a2a7828742823082a981a6749692764276807686a576a5a964a4726072a752874232a17041327082a985a6))).map Grid.toRows)
private def box36647_10_gram352_run16 : Option (Grid 11) := box36647_10_gram352_run16Rows.map Grid.ofRows
private theorem box36647_10_gram352_run16_eq : (box36647_10_gram352_run8.bind (run row36647Orientation.signs 8 0x9184817498a287a281a2a7828742823082a981a6749692764276807686a576a5a964a4726072a752874232a17041327082a985a6)) = box36647_10_gram352_run16 := by decide +kernel

private def box36647_10_gram352_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram352_run16.bind (run row36647Orientation.signs 8 0x9184817498a287a281a2a7828742823082a981a6749692764276807686a576a5a964a472))).map Grid.toRows)
private def box36647_10_gram352_run24 : Option (Grid 11) := box36647_10_gram352_run24Rows.map Grid.ofRows
private theorem box36647_10_gram352_run24_eq : (box36647_10_gram352_run16.bind (run row36647Orientation.signs 8 0x9184817498a287a281a2a7828742823082a981a6749692764276807686a576a5a964a472)) = box36647_10_gram352_run24 := by decide +kernel

private def box36647_10_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram352_run24.bind (run row36647Orientation.signs 8 0x9184817498a287a281a2a7828742823082a981a6))).map Grid.toRows)
private def box36647_10_gram352_run32 : Option (Grid 11) := box36647_10_gram352_run32Rows.map Grid.ofRows
private theorem box36647_10_gram352_run32_eq : (box36647_10_gram352_run24.bind (run row36647Orientation.signs 8 0x9184817498a287a281a2a7828742823082a981a6)) = box36647_10_gram352_run32 := by decide +kernel

private def box36647_10_gram352_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram352_run32.bind (run row36647Orientation.signs 2 0x91848174))).map Grid.toRows)
private def box36647_10_gram352_run40 : Option (Grid 11) := box36647_10_gram352_run40Rows.map Grid.ofRows
private theorem box36647_10_gram352_run40_eq : (box36647_10_gram352_run32.bind (run row36647Orientation.signs 2 0x91848174)) = box36647_10_gram352_run40 := by decide +kernel

private theorem box36647_10_gram352_run : box36647_10_gram342_right.bind (run row36647Orientation.signs 42 0x9184817498a287a281a2a7828742823082a981a6749692764276807686a576a5a964a4726072a752874232a17041327082a985a6749642763176217686a576a582a572a56175a7657465a2654265716563727652) = box36647_10_gram352_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x9184817498a287a281a2a7828742823082a981a6749692764276807686a576a5a964a4726072a752874232a17041327082a985a6749642763176217686a576a582a572a56175a7657465a2654265716563727652 box36647_10_gram352_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x9184817498a287a281a2a7828742823082a981a6749692764276807686a576a5a964a4726072a752874232a17041327082a985a6749642763176217686a576a582a572a5 box36647_10_gram352_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x9184817498a287a281a2a7828742823082a981a6749692764276807686a576a5a964a4726072a752874232a17041327082a985a6 box36647_10_gram352_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x9184817498a287a281a2a7828742823082a981a6749692764276807686a576a5a964a472 box36647_10_gram352_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x9184817498a287a281a2a7828742823082a981a6 box36647_10_gram352_run32_eq (box36647_10_gram352_run40_eq)))))

def box36647_10_gram352 : Tree 11 := .close 42 0x9184817498a287a281a2a7828742823082a981a6749692764276807686a576a5a964a4726072a752874232a17041327082a985a6749642763176217686a576a582a572a56175a7657465a2654265716563727652
private theorem box36647_10_gram352_checked : box36647_10_gram352.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram342_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram352_run (by decide +kernel)

def box36647_10_gram342 : Tree 11 := .split 11 0x8230a964985485a6a496749642968694619498649564 5 6 (186420925855643) box36647_10_gram343 box36647_10_gram352
private theorem box36647_10_gram342_checked : box36647_10_gram342.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram341_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram342_run box36647_10_gram342_left_eq box36647_10_gram342_right_eq box36647_10_gram343_checked box36647_10_gram352_checked

private def box36647_10_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram341_right.bind (run row36647Orientation.signs 5 0x42764296749598649564))).map Grid.toRows)
private def box36647_10_gram353_run0 : Option (Grid 11) := box36647_10_gram353_run0Rows.map Grid.ofRows
private theorem box36647_10_gram353_run0_eq : (box36647_10_gram341_right.bind (run row36647Orientation.signs 5 0x42764296749598649564)) = box36647_10_gram353_run0 := by decide +kernel

private theorem box36647_10_gram353_run : box36647_10_gram341_right.bind (run row36647Orientation.signs 5 0x42764296749598649564) = box36647_10_gram353_run0 :=
  box36647_10_gram353_run0_eq

private def box36647_10_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram353_run0 0 0 5 6 (186420925855643) false).map Grid.toRows)
private def box36647_10_gram353_left : Option (Grid 11) := box36647_10_gram353_leftRows.map Grid.ofRows
private theorem box36647_10_gram353_left_eq : splitChild? row36647Orientation.signs box36647_10_gram353_run0 0 0 5 6 (186420925855643) false = box36647_10_gram353_left := by decide +kernel

private def box36647_10_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram353_run0 0 0 5 6 (186420925855643) true).map Grid.toRows)
private def box36647_10_gram353_right : Option (Grid 11) := box36647_10_gram353_rightRows.map Grid.ofRows
private theorem box36647_10_gram353_right_eq : splitChild? row36647Orientation.signs box36647_10_gram353_run0 0 0 5 6 (186420925855643) true = box36647_10_gram353_right := by decide +kernel

private def box36647_10_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram353_left.bind (run row36647Orientation.signs 2 0x21a5a265))).map Grid.toRows)
private def box36647_10_gram354_run0 : Option (Grid 11) := box36647_10_gram354_run0Rows.map Grid.ofRows
private theorem box36647_10_gram354_run0_eq : (box36647_10_gram353_left.bind (run row36647Orientation.signs 2 0x21a5a265)) = box36647_10_gram354_run0 := by decide +kernel

private theorem box36647_10_gram354_run : box36647_10_gram353_left.bind (run row36647Orientation.signs 2 0x21a5a265) = box36647_10_gram354_run0 :=
  box36647_10_gram354_run0_eq

private def box36647_10_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram354_run0 0 0 4 5 (11066392646450) false).map Grid.toRows)
private def box36647_10_gram354_left : Option (Grid 11) := box36647_10_gram354_leftRows.map Grid.ofRows
private theorem box36647_10_gram354_left_eq : splitChild? row36647Orientation.signs box36647_10_gram354_run0 0 0 4 5 (11066392646450) false = box36647_10_gram354_left := by decide +kernel

private def box36647_10_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram354_run0 0 0 4 5 (11066392646450) true).map Grid.toRows)
private def box36647_10_gram354_right : Option (Grid 11) := box36647_10_gram354_rightRows.map Grid.ofRows
private theorem box36647_10_gram354_right_eq : splitChild? row36647Orientation.signs box36647_10_gram354_run0 0 0 4 5 (11066392646450) true = box36647_10_gram354_right := by decide +kernel

private def box36647_10_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram354_left.bind (run row36647Orientation.signs 8 0x985463725062605240519041421085a682a686a4915450626052405143a8a465506260525041))).map Grid.toRows)
private def box36647_10_gram355_run0 : Option (Grid 11) := box36647_10_gram355_run0Rows.map Grid.ofRows
private theorem box36647_10_gram355_run0_eq : (box36647_10_gram354_left.bind (run row36647Orientation.signs 8 0x985463725062605240519041421085a682a686a4915450626052405143a8a465506260525041)) = box36647_10_gram355_run0 := by decide +kernel

private def box36647_10_gram355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram355_run0.bind (run row36647Orientation.signs 8 0x985463725062605240519041421085a682a686a49154))).map Grid.toRows)
private def box36647_10_gram355_run8 : Option (Grid 11) := box36647_10_gram355_run8Rows.map Grid.ofRows
private theorem box36647_10_gram355_run8_eq : (box36647_10_gram355_run0.bind (run row36647Orientation.signs 8 0x985463725062605240519041421085a682a686a49154)) = box36647_10_gram355_run8 := by decide +kernel

private def box36647_10_gram355_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram355_run8.bind (run row36647Orientation.signs 3 0x985463725062))).map Grid.toRows)
private def box36647_10_gram355_run16 : Option (Grid 11) := box36647_10_gram355_run16Rows.map Grid.ofRows
private theorem box36647_10_gram355_run16_eq : (box36647_10_gram355_run8.bind (run row36647Orientation.signs 3 0x985463725062)) = box36647_10_gram355_run16 := by decide +kernel

private theorem box36647_10_gram355_run : box36647_10_gram354_left.bind (run row36647Orientation.signs 19 0x985463725062605240519041421085a682a686a4915450626052405143a8a465506260525041) = box36647_10_gram355_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x985463725062605240519041421085a682a686a4915450626052405143a8a465506260525041 box36647_10_gram355_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x985463725062605240519041421085a682a686a49154 box36647_10_gram355_run8_eq (box36647_10_gram355_run16_eq))

private def box36647_10_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram355_run16 0 0 4 6 (-161370278254331) false).map Grid.toRows)
private def box36647_10_gram355_left : Option (Grid 11) := box36647_10_gram355_leftRows.map Grid.ofRows
private theorem box36647_10_gram355_left_eq : splitChild? row36647Orientation.signs box36647_10_gram355_run16 0 0 4 6 (-161370278254331) false = box36647_10_gram355_left := by decide +kernel

private def box36647_10_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram355_run16 0 0 4 6 (-161370278254331) true).map Grid.toRows)
private def box36647_10_gram355_right : Option (Grid 11) := box36647_10_gram355_rightRows.map Grid.ofRows
private theorem box36647_10_gram355_right_eq : splitChild? row36647Orientation.signs box36647_10_gram355_run16 0 0 4 6 (-161370278254331) true = box36647_10_gram355_right := by decide +kernel

private def box36647_10_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram355_left.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8a29892a6a984a3846384a9649854865481548054a48243826372506260528542a32132703160821085a982a950983176809561946384a96498548654915481542154706185a9a465426571656194a96495646154))).map Grid.toRows)
private def box36647_10_gram356_run0 : Option (Grid 11) := box36647_10_gram356_run0Rows.map Grid.ofRows
private theorem box36647_10_gram356_run0_eq : (box36647_10_gram355_left.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8a29892a6a984a3846384a9649854865481548054a48243826372506260528542a32132703160821085a982a950983176809561946384a96498548654915481542154706185a9a465426571656194a96495646154)) = box36647_10_gram356_run0 := by decide +kernel

private def box36647_10_gram356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram356_run0.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8a29892a6a984a3846384a9649854865481548054a48243826372506260528542a32132703160821085a982a950983176809561946384a964985486549154815421547061))).map Grid.toRows)
private def box36647_10_gram356_run8 : Option (Grid 11) := box36647_10_gram356_run8Rows.map Grid.ofRows
private theorem box36647_10_gram356_run8_eq : (box36647_10_gram356_run0.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8a29892a6a984a3846384a9649854865481548054a48243826372506260528542a32132703160821085a982a950983176809561946384a964985486549154815421547061)) = box36647_10_gram356_run8 := by decide +kernel

private def box36647_10_gram356_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram356_run8.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8a29892a6a984a3846384a9649854865481548054a48243826372506260528542a32132703160821085a982a95098317680956194))).map Grid.toRows)
private def box36647_10_gram356_run16 : Option (Grid 11) := box36647_10_gram356_run16Rows.map Grid.ofRows
private theorem box36647_10_gram356_run16_eq : (box36647_10_gram356_run8.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8a29892a6a984a3846384a9649854865481548054a48243826372506260528542a32132703160821085a982a95098317680956194)) = box36647_10_gram356_run16 := by decide +kernel

private def box36647_10_gram356_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram356_run16.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8a29892a6a984a3846384a9649854865481548054a48243826372506260528542a3213270))).map Grid.toRows)
private def box36647_10_gram356_run24 : Option (Grid 11) := box36647_10_gram356_run24Rows.map Grid.ofRows
private theorem box36647_10_gram356_run24_eq : (box36647_10_gram356_run16.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8a29892a6a984a3846384a9649854865481548054a48243826372506260528542a3213270)) = box36647_10_gram356_run24 := by decide +kernel

private def box36647_10_gram356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram356_run24.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8a29892a6a984a3846384a9649854865481548054))).map Grid.toRows)
private def box36647_10_gram356_run32 : Option (Grid 11) := box36647_10_gram356_run32Rows.map Grid.ofRows
private theorem box36647_10_gram356_run32_eq : (box36647_10_gram356_run24.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8a29892a6a984a3846384a9649854865481548054)) = box36647_10_gram356_run32 := by decide +kernel

private def box36647_10_gram356_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram356_run32.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8a29892a6))).map Grid.toRows)
private def box36647_10_gram356_run40 : Option (Grid 11) := box36647_10_gram356_run40Rows.map Grid.ofRows
private theorem box36647_10_gram356_run40_eq : (box36647_10_gram356_run32.bind (run row36647Orientation.signs 8 0x8032324132803160821082a943a892a842a8a29892a6)) = box36647_10_gram356_run40 := by decide +kernel

private def box36647_10_gram356_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram356_run40.bind (run row36647Orientation.signs 3 0x803232413280))).map Grid.toRows)
private def box36647_10_gram356_run48 : Option (Grid 11) := box36647_10_gram356_run48Rows.map Grid.ofRows
private theorem box36647_10_gram356_run48_eq : (box36647_10_gram356_run40.bind (run row36647Orientation.signs 3 0x803232413280)) = box36647_10_gram356_run48 := by decide +kernel

private theorem box36647_10_gram356_run : box36647_10_gram355_left.bind (run row36647Orientation.signs 51 0x8032324132803160821082a943a892a842a8a29892a6a984a3846384a9649854865481548054a48243826372506260528542a32132703160821085a982a950983176809561946384a96498548654915481542154706185a9a465426571656194a96495646154) = box36647_10_gram356_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x8032324132803160821082a943a892a842a8a29892a6a984a3846384a9649854865481548054a48243826372506260528542a32132703160821085a982a950983176809561946384a96498548654915481542154706185a9a465426571656194a96495646154 box36647_10_gram356_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x8032324132803160821082a943a892a842a8a29892a6a984a3846384a9649854865481548054a48243826372506260528542a32132703160821085a982a950983176809561946384a964985486549154815421547061 box36647_10_gram356_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x8032324132803160821082a943a892a842a8a29892a6a984a3846384a9649854865481548054a48243826372506260528542a32132703160821085a982a95098317680956194 box36647_10_gram356_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x8032324132803160821082a943a892a842a8a29892a6a984a3846384a9649854865481548054a48243826372506260528542a3213270 box36647_10_gram356_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x8032324132803160821082a943a892a842a8a29892a6a984a3846384a9649854865481548054 box36647_10_gram356_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x8032324132803160821082a943a892a842a8a29892a6 box36647_10_gram356_run40_eq (box36647_10_gram356_run48_eq))))))

def box36647_10_gram356 : Tree 11 := .close 51 0x8032324132803160821082a943a892a842a8a29892a6a984a3846384a9649854865481548054a48243826372506260528542a32132703160821085a982a950983176809561946384a96498548654915481542154706185a9a465426571656194a96495646154
private theorem box36647_10_gram356_checked : box36647_10_gram356.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram355_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram356_run (by decide +kernel)

private def box36647_10_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram355_right.bind (run row36647Orientation.signs 8 0x21a0a098985490548054a08350429041a3213160421085a940a831768095a0656384a084a96498548654715421549054a05260524052504285a974958095a46542656194a9649564))).map Grid.toRows)
private def box36647_10_gram357_run0 : Option (Grid 11) := box36647_10_gram357_run0Rows.map Grid.ofRows
private theorem box36647_10_gram357_run0_eq : (box36647_10_gram355_right.bind (run row36647Orientation.signs 8 0x21a0a098985490548054a08350429041a3213160421085a940a831768095a0656384a084a96498548654715421549054a05260524052504285a974958095a46542656194a9649564)) = box36647_10_gram357_run0 := by decide +kernel

private def box36647_10_gram357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram357_run0.bind (run row36647Orientation.signs 8 0x21a0a098985490548054a08350429041a3213160421085a940a831768095a0656384a084a96498548654715421549054a052605240525042))).map Grid.toRows)
private def box36647_10_gram357_run8 : Option (Grid 11) := box36647_10_gram357_run8Rows.map Grid.ofRows
private theorem box36647_10_gram357_run8_eq : (box36647_10_gram357_run0.bind (run row36647Orientation.signs 8 0x21a0a098985490548054a08350429041a3213160421085a940a831768095a0656384a084a96498548654715421549054a052605240525042)) = box36647_10_gram357_run8 := by decide +kernel

private def box36647_10_gram357_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram357_run8.bind (run row36647Orientation.signs 8 0x21a0a098985490548054a08350429041a3213160421085a940a831768095a0656384a084a9649854))).map Grid.toRows)
private def box36647_10_gram357_run16 : Option (Grid 11) := box36647_10_gram357_run16Rows.map Grid.ofRows
private theorem box36647_10_gram357_run16_eq : (box36647_10_gram357_run8.bind (run row36647Orientation.signs 8 0x21a0a098985490548054a08350429041a3213160421085a940a831768095a0656384a084a9649854)) = box36647_10_gram357_run16 := by decide +kernel

private def box36647_10_gram357_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram357_run16.bind (run row36647Orientation.signs 8 0x21a0a098985490548054a08350429041a3213160421085a9))).map Grid.toRows)
private def box36647_10_gram357_run24 : Option (Grid 11) := box36647_10_gram357_run24Rows.map Grid.ofRows
private theorem box36647_10_gram357_run24_eq : (box36647_10_gram357_run16.bind (run row36647Orientation.signs 8 0x21a0a098985490548054a08350429041a3213160421085a9)) = box36647_10_gram357_run24 := by decide +kernel

private def box36647_10_gram357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram357_run24.bind (run row36647Orientation.signs 4 0x21a0a09898549054))).map Grid.toRows)
private def box36647_10_gram357_run32 : Option (Grid 11) := box36647_10_gram357_run32Rows.map Grid.ofRows
private theorem box36647_10_gram357_run32_eq : (box36647_10_gram357_run24.bind (run row36647Orientation.signs 4 0x21a0a09898549054)) = box36647_10_gram357_run32 := by decide +kernel

private theorem box36647_10_gram357_run : box36647_10_gram355_right.bind (run row36647Orientation.signs 36 0x21a0a098985490548054a08350429041a3213160421085a940a831768095a0656384a084a96498548654715421549054a05260524052504285a974958095a46542656194a9649564) = box36647_10_gram357_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x21a0a098985490548054a08350429041a3213160421085a940a831768095a0656384a084a96498548654715421549054a05260524052504285a974958095a46542656194a9649564 box36647_10_gram357_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x21a0a098985490548054a08350429041a3213160421085a940a831768095a0656384a084a96498548654715421549054a052605240525042 box36647_10_gram357_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x21a0a098985490548054a08350429041a3213160421085a940a831768095a0656384a084a9649854 box36647_10_gram357_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x21a0a098985490548054a08350429041a3213160421085a9 box36647_10_gram357_run24_eq (box36647_10_gram357_run32_eq))))

def box36647_10_gram357 : Tree 11 := .close 36 0x21a0a098985490548054a08350429041a3213160421085a940a831768095a0656384a084a96498548654715421549054a05260524052504285a974958095a46542656194a9649564
private theorem box36647_10_gram357_checked : box36647_10_gram357.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram355_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram357_run (by decide +kernel)

def box36647_10_gram355 : Tree 11 := .split 19 0x985463725062605240519041421085a682a686a4915450626052405143a8a465506260525041 4 6 (-161370278254331) box36647_10_gram356 box36647_10_gram357
private theorem box36647_10_gram355_checked : box36647_10_gram355.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram354_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram355_run box36647_10_gram355_left_eq box36647_10_gram355_right_eq box36647_10_gram356_checked box36647_10_gram357_checked

private def box36647_10_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram354_right.bind (run row36647Orientation.signs 8 0x82a99854854282a99854854282a99854854282a99854854282a998548542823082a99854854282a9985450626052854282a9986482a686a4a9649154a465426595648154a06242515041))).map Grid.toRows)
private def box36647_10_gram358_run0 : Option (Grid 11) := box36647_10_gram358_run0Rows.map Grid.ofRows
private theorem box36647_10_gram358_run0_eq : (box36647_10_gram354_right.bind (run row36647Orientation.signs 8 0x82a99854854282a99854854282a99854854282a99854854282a998548542823082a99854854282a9985450626052854282a9986482a686a4a9649154a465426595648154a06242515041)) = box36647_10_gram358_run0 := by decide +kernel

private def box36647_10_gram358_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram358_run0.bind (run row36647Orientation.signs 8 0x82a99854854282a99854854282a99854854282a99854854282a998548542823082a99854854282a9985450626052854282a9986482a686a4a964))).map Grid.toRows)
private def box36647_10_gram358_run8 : Option (Grid 11) := box36647_10_gram358_run8Rows.map Grid.ofRows
private theorem box36647_10_gram358_run8_eq : (box36647_10_gram358_run0.bind (run row36647Orientation.signs 8 0x82a99854854282a99854854282a99854854282a99854854282a998548542823082a99854854282a9985450626052854282a9986482a686a4a964)) = box36647_10_gram358_run8 := by decide +kernel

private def box36647_10_gram358_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram358_run8.bind (run row36647Orientation.signs 8 0x82a99854854282a99854854282a99854854282a99854854282a998548542823082a99854854282a99854))).map Grid.toRows)
private def box36647_10_gram358_run16 : Option (Grid 11) := box36647_10_gram358_run16Rows.map Grid.ofRows
private theorem box36647_10_gram358_run16_eq : (box36647_10_gram358_run8.bind (run row36647Orientation.signs 8 0x82a99854854282a99854854282a99854854282a99854854282a998548542823082a99854854282a99854)) = box36647_10_gram358_run16 := by decide +kernel

private def box36647_10_gram358_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram358_run16.bind (run row36647Orientation.signs 8 0x82a99854854282a99854854282a99854854282a99854854282a9))).map Grid.toRows)
private def box36647_10_gram358_run24 : Option (Grid 11) := box36647_10_gram358_run24Rows.map Grid.ofRows
private theorem box36647_10_gram358_run24_eq : (box36647_10_gram358_run16.bind (run row36647Orientation.signs 8 0x82a99854854282a99854854282a99854854282a99854854282a9)) = box36647_10_gram358_run24 := by decide +kernel

private def box36647_10_gram358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram358_run24.bind (run row36647Orientation.signs 5 0x82a99854854282a99854))).map Grid.toRows)
private def box36647_10_gram358_run32 : Option (Grid 11) := box36647_10_gram358_run32Rows.map Grid.ofRows
private theorem box36647_10_gram358_run32_eq : (box36647_10_gram358_run24.bind (run row36647Orientation.signs 5 0x82a99854854282a99854)) = box36647_10_gram358_run32 := by decide +kernel

private theorem box36647_10_gram358_run : box36647_10_gram354_right.bind (run row36647Orientation.signs 37 0x82a99854854282a99854854282a99854854282a99854854282a998548542823082a99854854282a9985450626052854282a9986482a686a4a9649154a465426595648154a06242515041) = box36647_10_gram358_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x82a99854854282a99854854282a99854854282a99854854282a998548542823082a99854854282a9985450626052854282a9986482a686a4a9649154a465426595648154a06242515041 box36647_10_gram358_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x82a99854854282a99854854282a99854854282a99854854282a998548542823082a99854854282a9985450626052854282a9986482a686a4a964 box36647_10_gram358_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x82a99854854282a99854854282a99854854282a99854854282a998548542823082a99854854282a99854 box36647_10_gram358_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x82a99854854282a99854854282a99854854282a99854854282a9 box36647_10_gram358_run24_eq (box36647_10_gram358_run32_eq))))

private def box36647_10_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram358_run32 0 0 4 6 (-161370278254331) false).map Grid.toRows)
private def box36647_10_gram358_left : Option (Grid 11) := box36647_10_gram358_leftRows.map Grid.ofRows
private theorem box36647_10_gram358_left_eq : splitChild? row36647Orientation.signs box36647_10_gram358_run32 0 0 4 6 (-161370278254331) false = box36647_10_gram358_left := by decide +kernel

private def box36647_10_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram358_run32 0 0 4 6 (-161370278254331) true).map Grid.toRows)
private def box36647_10_gram358_right : Option (Grid 11) := box36647_10_gram358_rightRows.map Grid.ofRows
private theorem box36647_10_gram358_right_eq : splitChild? row36647Orientation.signs box36647_10_gram358_run32 0 0 4 6 (-161370278254331) true = box36647_10_gram358_right := by decide +kernel

private def box36647_10_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram358_left.bind (run row36647Orientation.signs 8 0x85a94296809521656194a964985492549154905185a9a465a9649564))).map Grid.toRows)
private def box36647_10_gram359_run0 : Option (Grid 11) := box36647_10_gram359_run0Rows.map Grid.ofRows
private theorem box36647_10_gram359_run0_eq : (box36647_10_gram358_left.bind (run row36647Orientation.signs 8 0x85a94296809521656194a964985492549154905185a9a465a9649564)) = box36647_10_gram359_run0 := by decide +kernel

private def box36647_10_gram359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram359_run0.bind (run row36647Orientation.signs 6 0x85a94296809521656194a964))).map Grid.toRows)
private def box36647_10_gram359_run8 : Option (Grid 11) := box36647_10_gram359_run8Rows.map Grid.ofRows
private theorem box36647_10_gram359_run8_eq : (box36647_10_gram359_run0.bind (run row36647Orientation.signs 6 0x85a94296809521656194a964)) = box36647_10_gram359_run8 := by decide +kernel

private theorem box36647_10_gram359_run : box36647_10_gram358_left.bind (run row36647Orientation.signs 14 0x85a94296809521656194a964985492549154905185a9a465a9649564) = box36647_10_gram359_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x85a94296809521656194a964985492549154905185a9a465a9649564 box36647_10_gram359_run0_eq (box36647_10_gram359_run8_eq)

private def box36647_10_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram359_run8 0 0 4 5 (17329054546778) false).map Grid.toRows)
private def box36647_10_gram359_left : Option (Grid 11) := box36647_10_gram359_leftRows.map Grid.ofRows
private theorem box36647_10_gram359_left_eq : splitChild? row36647Orientation.signs box36647_10_gram359_run8 0 0 4 5 (17329054546778) false = box36647_10_gram359_left := by decide +kernel

private def box36647_10_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram359_run8 0 0 4 5 (17329054546778) true).map Grid.toRows)
private def box36647_10_gram359_right : Option (Grid 11) := box36647_10_gram359_rightRows.map Grid.ofRows
private theorem box36647_10_gram359_right_eq : splitChild? row36647Orientation.signs box36647_10_gram359_run8 0 0 4 5 (17329054546778) true = box36647_10_gram359_right := by decide +kernel

private def box36647_10_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram359_left.bind (run row36647Orientation.signs 8 0x84a2a482821082a9a9649854815480548542405182108195a46542658154805450626052425140515041))).map Grid.toRows)
private def box36647_10_gram360_run0 : Option (Grid 11) := box36647_10_gram360_run0Rows.map Grid.ofRows
private theorem box36647_10_gram360_run0_eq : (box36647_10_gram359_left.bind (run row36647Orientation.signs 8 0x84a2a482821082a9a9649854815480548542405182108195a46542658154805450626052425140515041)) = box36647_10_gram360_run0 := by decide +kernel

private def box36647_10_gram360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram360_run0.bind (run row36647Orientation.signs 8 0x84a2a482821082a9a9649854815480548542405182108195a465))).map Grid.toRows)
private def box36647_10_gram360_run8 : Option (Grid 11) := box36647_10_gram360_run8Rows.map Grid.ofRows
private theorem box36647_10_gram360_run8_eq : (box36647_10_gram360_run0.bind (run row36647Orientation.signs 8 0x84a2a482821082a9a9649854815480548542405182108195a465)) = box36647_10_gram360_run8 := by decide +kernel

private def box36647_10_gram360_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram360_run8.bind (run row36647Orientation.signs 5 0x84a2a482821082a9a964))).map Grid.toRows)
private def box36647_10_gram360_run16 : Option (Grid 11) := box36647_10_gram360_run16Rows.map Grid.ofRows
private theorem box36647_10_gram360_run16_eq : (box36647_10_gram360_run8.bind (run row36647Orientation.signs 5 0x84a2a482821082a9a964)) = box36647_10_gram360_run16 := by decide +kernel

private theorem box36647_10_gram360_run : box36647_10_gram359_left.bind (run row36647Orientation.signs 21 0x84a2a482821082a9a9649854815480548542405182108195a46542658154805450626052425140515041) = box36647_10_gram360_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x84a2a482821082a9a9649854815480548542405182108195a46542658154805450626052425140515041 box36647_10_gram360_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x84a2a482821082a9a9649854815480548542405182108195a465 box36647_10_gram360_run8_eq (box36647_10_gram360_run16_eq))

def box36647_10_gram360 : Tree 11 := .close 21 0x84a2a482821082a9a9649854815480548542405182108195a46542658154805450626052425140515041
private theorem box36647_10_gram360_checked : box36647_10_gram360.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram359_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram360_run (by decide +kernel)

private def box36647_10_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram359_right.bind (run row36647Orientation.signs 8 0x40a88095409590855084985490548054a4524051a021502185a94296a964956492542154a4524251))).map Grid.toRows)
private def box36647_10_gram361_run0 : Option (Grid 11) := box36647_10_gram361_run0Rows.map Grid.ofRows
private theorem box36647_10_gram361_run0_eq : (box36647_10_gram359_right.bind (run row36647Orientation.signs 8 0x40a88095409590855084985490548054a4524051a021502185a94296a964956492542154a4524251)) = box36647_10_gram361_run0 := by decide +kernel

private def box36647_10_gram361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram361_run0.bind (run row36647Orientation.signs 8 0x40a88095409590855084985490548054a4524051a0215021))).map Grid.toRows)
private def box36647_10_gram361_run8 : Option (Grid 11) := box36647_10_gram361_run8Rows.map Grid.ofRows
private theorem box36647_10_gram361_run8_eq : (box36647_10_gram361_run0.bind (run row36647Orientation.signs 8 0x40a88095409590855084985490548054a4524051a0215021)) = box36647_10_gram361_run8 := by decide +kernel

private def box36647_10_gram361_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram361_run8.bind (run row36647Orientation.signs 4 0x40a8809540959085))).map Grid.toRows)
private def box36647_10_gram361_run16 : Option (Grid 11) := box36647_10_gram361_run16Rows.map Grid.ofRows
private theorem box36647_10_gram361_run16_eq : (box36647_10_gram361_run8.bind (run row36647Orientation.signs 4 0x40a8809540959085)) = box36647_10_gram361_run16 := by decide +kernel

private theorem box36647_10_gram361_run : box36647_10_gram359_right.bind (run row36647Orientation.signs 20 0x40a88095409590855084985490548054a4524051a021502185a94296a964956492542154a4524251) = box36647_10_gram361_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x40a88095409590855084985490548054a4524051a021502185a94296a964956492542154a4524251 box36647_10_gram361_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x40a88095409590855084985490548054a4524051a0215021 box36647_10_gram361_run8_eq (box36647_10_gram361_run16_eq))

def box36647_10_gram361 : Tree 11 := .close 20 0x40a88095409590855084985490548054a4524051a021502185a94296a964956492542154a4524251
private theorem box36647_10_gram361_checked : box36647_10_gram361.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram359_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram361_run (by decide +kernel)

def box36647_10_gram359 : Tree 11 := .split 14 0x85a94296809521656194a964985492549154905185a9a465a9649564 4 5 (17329054546778) box36647_10_gram360 box36647_10_gram361
private theorem box36647_10_gram359_checked : box36647_10_gram359.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram358_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram359_run box36647_10_gram359_left_eq box36647_10_gram359_right_eq box36647_10_gram360_checked box36647_10_gram361_checked

private def box36647_10_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram358_right.bind (run row36647Orientation.signs 8 0xa4828290821090a88195a084985492549154905480544051a021502185a98095a96495649854215464525042905185a9a465426521656194a964956498548542))).map Grid.toRows)
private def box36647_10_gram362_run0 : Option (Grid 11) := box36647_10_gram362_run0Rows.map Grid.ofRows
private theorem box36647_10_gram362_run0_eq : (box36647_10_gram358_right.bind (run row36647Orientation.signs 8 0xa4828290821090a88195a084985492549154905480544051a021502185a98095a96495649854215464525042905185a9a465426521656194a964956498548542)) = box36647_10_gram362_run0 := by decide +kernel

private def box36647_10_gram362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram362_run0.bind (run row36647Orientation.signs 8 0xa4828290821090a88195a084985492549154905480544051a021502185a98095a96495649854215464525042905185a9))).map Grid.toRows)
private def box36647_10_gram362_run8 : Option (Grid 11) := box36647_10_gram362_run8Rows.map Grid.ofRows
private theorem box36647_10_gram362_run8_eq : (box36647_10_gram362_run0.bind (run row36647Orientation.signs 8 0xa4828290821090a88195a084985492549154905480544051a021502185a98095a96495649854215464525042905185a9)) = box36647_10_gram362_run8 := by decide +kernel

private def box36647_10_gram362_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram362_run8.bind (run row36647Orientation.signs 8 0xa4828290821090a88195a084985492549154905480544051a021502185a98095))).map Grid.toRows)
private def box36647_10_gram362_run16 : Option (Grid 11) := box36647_10_gram362_run16Rows.map Grid.ofRows
private theorem box36647_10_gram362_run16_eq : (box36647_10_gram362_run8.bind (run row36647Orientation.signs 8 0xa4828290821090a88195a084985492549154905480544051a021502185a98095)) = box36647_10_gram362_run16 := by decide +kernel

private def box36647_10_gram362_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram362_run16.bind (run row36647Orientation.signs 8 0xa4828290821090a88195a08498549254))).map Grid.toRows)
private def box36647_10_gram362_run24 : Option (Grid 11) := box36647_10_gram362_run24Rows.map Grid.ofRows
private theorem box36647_10_gram362_run24_eq : (box36647_10_gram362_run16.bind (run row36647Orientation.signs 8 0xa4828290821090a88195a08498549254)) = box36647_10_gram362_run24 := by decide +kernel

private theorem box36647_10_gram362_run : box36647_10_gram358_right.bind (run row36647Orientation.signs 32 0xa4828290821090a88195a084985492549154905480544051a021502185a98095a96495649854215464525042905185a9a465426521656194a964956498548542) = box36647_10_gram362_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0xa4828290821090a88195a084985492549154905480544051a021502185a98095a96495649854215464525042905185a9a465426521656194a964956498548542 box36647_10_gram362_run0_eq (run_from_eq row36647Orientation.signs 8 16 0xa4828290821090a88195a084985492549154905480544051a021502185a98095a96495649854215464525042905185a9 box36647_10_gram362_run8_eq (run_from_eq row36647Orientation.signs 8 8 0xa4828290821090a88195a084985492549154905480544051a021502185a98095 box36647_10_gram362_run16_eq (box36647_10_gram362_run24_eq)))

def box36647_10_gram362 : Tree 11 := .close 32 0xa4828290821090a88195a084985492549154905480544051a021502185a98095a96495649854215464525042905185a9a465426521656194a964956498548542
private theorem box36647_10_gram362_checked : box36647_10_gram362.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram358_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram362_run (by decide +kernel)

def box36647_10_gram358 : Tree 11 := .split 37 0x82a99854854282a99854854282a99854854282a99854854282a998548542823082a99854854282a9985450626052854282a9986482a686a4a9649154a465426595648154a06242515041 4 6 (-161370278254331) box36647_10_gram359 box36647_10_gram362
private theorem box36647_10_gram358_checked : box36647_10_gram358.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram354_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram358_run box36647_10_gram358_left_eq box36647_10_gram358_right_eq box36647_10_gram359_checked box36647_10_gram362_checked

def box36647_10_gram354 : Tree 11 := .split 2 0x21a5a265 4 5 (11066392646450) box36647_10_gram355 box36647_10_gram358
private theorem box36647_10_gram354_checked : box36647_10_gram354.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram353_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram354_run box36647_10_gram354_left_eq box36647_10_gram354_right_eq box36647_10_gram355_checked box36647_10_gram358_checked

private def box36647_10_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram353_right.bind (run row36647Orientation.signs 8 0x43a85062a32142763176a4657165637260726152704132707496957676a521a5a475a175617571a2a75276a572a5a7657465a265))).map Grid.toRows)
private def box36647_10_gram363_run0 : Option (Grid 11) := box36647_10_gram363_run0Rows.map Grid.ofRows
private theorem box36647_10_gram363_run0_eq : (box36647_10_gram353_right.bind (run row36647Orientation.signs 8 0x43a85062a32142763176a4657165637260726152704132707496957676a521a5a475a175617571a2a75276a572a5a7657465a265)) = box36647_10_gram363_run0 := by decide +kernel

private def box36647_10_gram363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram363_run0.bind (run row36647Orientation.signs 8 0x43a85062a32142763176a4657165637260726152704132707496957676a521a5a475a175))).map Grid.toRows)
private def box36647_10_gram363_run8 : Option (Grid 11) := box36647_10_gram363_run8Rows.map Grid.ofRows
private theorem box36647_10_gram363_run8_eq : (box36647_10_gram363_run0.bind (run row36647Orientation.signs 8 0x43a85062a32142763176a4657165637260726152704132707496957676a521a5a475a175)) = box36647_10_gram363_run8 := by decide +kernel

private def box36647_10_gram363_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram363_run8.bind (run row36647Orientation.signs 8 0x43a85062a32142763176a4657165637260726152))).map Grid.toRows)
private def box36647_10_gram363_run16 : Option (Grid 11) := box36647_10_gram363_run16Rows.map Grid.ofRows
private theorem box36647_10_gram363_run16_eq : (box36647_10_gram363_run8.bind (run row36647Orientation.signs 8 0x43a85062a32142763176a4657165637260726152)) = box36647_10_gram363_run16 := by decide +kernel

private def box36647_10_gram363_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram363_run16.bind (run row36647Orientation.signs 2 0x43a85062))).map Grid.toRows)
private def box36647_10_gram363_run24 : Option (Grid 11) := box36647_10_gram363_run24Rows.map Grid.ofRows
private theorem box36647_10_gram363_run24_eq : (box36647_10_gram363_run16.bind (run row36647Orientation.signs 2 0x43a85062)) = box36647_10_gram363_run24 := by decide +kernel

private theorem box36647_10_gram363_run : box36647_10_gram353_right.bind (run row36647Orientation.signs 26 0x43a85062a32142763176a4657165637260726152704132707496957676a521a5a475a175617571a2a75276a572a5a7657465a265) = box36647_10_gram363_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x43a85062a32142763176a4657165637260726152704132707496957676a521a5a475a175617571a2a75276a572a5a7657465a265 box36647_10_gram363_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x43a85062a32142763176a4657165637260726152704132707496957676a521a5a475a175 box36647_10_gram363_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x43a85062a32142763176a4657165637260726152 box36647_10_gram363_run16_eq (box36647_10_gram363_run24_eq)))

private def box36647_10_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram363_run24 0 0 4 5 (11066392646450) false).map Grid.toRows)
private def box36647_10_gram363_left : Option (Grid 11) := box36647_10_gram363_leftRows.map Grid.ofRows
private theorem box36647_10_gram363_left_eq : splitChild? row36647Orientation.signs box36647_10_gram363_run24 0 0 4 5 (11066392646450) false = box36647_10_gram363_left := by decide +kernel

private def box36647_10_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram363_run24 0 0 4 5 (11066392646450) true).map Grid.toRows)
private def box36647_10_gram363_right : Option (Grid 11) := box36647_10_gram363_rightRows.map Grid.ofRows
private theorem box36647_10_gram363_right_eq : splitChild? row36647Orientation.signs box36647_10_gram363_run24 0 0 4 5 (11066392646450) true = box36647_10_gram363_right := by decide +kernel

private def box36647_10_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram363_left.bind (run row36647Orientation.signs 8 0xa4828230421082a99854804332a1405143a885a682a686a4a9643154506260525342a321421043a8317621a5a175a465426571656194915463725062605240515041a3213270))).map Grid.toRows)
private def box36647_10_gram364_run0 : Option (Grid 11) := box36647_10_gram364_run0Rows.map Grid.ofRows
private theorem box36647_10_gram364_run0_eq : (box36647_10_gram363_left.bind (run row36647Orientation.signs 8 0xa4828230421082a99854804332a1405143a885a682a686a4a9643154506260525342a321421043a8317621a5a175a465426571656194915463725062605240515041a3213270)) = box36647_10_gram364_run0 := by decide +kernel

private def box36647_10_gram364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram364_run0.bind (run row36647Orientation.signs 8 0xa4828230421082a99854804332a1405143a885a682a686a4a9643154506260525342a321421043a8317621a5a175a465426571656194))).map Grid.toRows)
private def box36647_10_gram364_run8 : Option (Grid 11) := box36647_10_gram364_run8Rows.map Grid.ofRows
private theorem box36647_10_gram364_run8_eq : (box36647_10_gram364_run0.bind (run row36647Orientation.signs 8 0xa4828230421082a99854804332a1405143a885a682a686a4a9643154506260525342a321421043a8317621a5a175a465426571656194)) = box36647_10_gram364_run8 := by decide +kernel

private def box36647_10_gram364_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram364_run8.bind (run row36647Orientation.signs 8 0xa4828230421082a99854804332a1405143a885a682a686a4a9643154506260525342a3214210))).map Grid.toRows)
private def box36647_10_gram364_run16 : Option (Grid 11) := box36647_10_gram364_run16Rows.map Grid.ofRows
private theorem box36647_10_gram364_run16_eq : (box36647_10_gram364_run8.bind (run row36647Orientation.signs 8 0xa4828230421082a99854804332a1405143a885a682a686a4a9643154506260525342a3214210)) = box36647_10_gram364_run16 := by decide +kernel

private def box36647_10_gram364_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram364_run16.bind (run row36647Orientation.signs 8 0xa4828230421082a99854804332a1405143a885a682a6))).map Grid.toRows)
private def box36647_10_gram364_run24 : Option (Grid 11) := box36647_10_gram364_run24Rows.map Grid.ofRows
private theorem box36647_10_gram364_run24_eq : (box36647_10_gram364_run16.bind (run row36647Orientation.signs 8 0xa4828230421082a99854804332a1405143a885a682a6)) = box36647_10_gram364_run24 := by decide +kernel

private def box36647_10_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram364_run24.bind (run row36647Orientation.signs 3 0xa48282304210))).map Grid.toRows)
private def box36647_10_gram364_run32 : Option (Grid 11) := box36647_10_gram364_run32Rows.map Grid.ofRows
private theorem box36647_10_gram364_run32_eq : (box36647_10_gram364_run24.bind (run row36647Orientation.signs 3 0xa48282304210)) = box36647_10_gram364_run32 := by decide +kernel

private theorem box36647_10_gram364_run : box36647_10_gram363_left.bind (run row36647Orientation.signs 35 0xa4828230421082a99854804332a1405143a885a682a686a4a9643154506260525342a321421043a8317621a5a175a465426571656194915463725062605240515041a3213270) = box36647_10_gram364_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0xa4828230421082a99854804332a1405143a885a682a686a4a9643154506260525342a321421043a8317621a5a175a465426571656194915463725062605240515041a3213270 box36647_10_gram364_run0_eq (run_from_eq row36647Orientation.signs 8 19 0xa4828230421082a99854804332a1405143a885a682a686a4a9643154506260525342a321421043a8317621a5a175a465426571656194 box36647_10_gram364_run8_eq (run_from_eq row36647Orientation.signs 8 11 0xa4828230421082a99854804332a1405143a885a682a686a4a9643154506260525342a3214210 box36647_10_gram364_run16_eq (run_from_eq row36647Orientation.signs 8 3 0xa4828230421082a99854804332a1405143a885a682a6 box36647_10_gram364_run24_eq (box36647_10_gram364_run32_eq))))

def box36647_10_gram364 : Tree 11 := .close 35 0xa4828230421082a99854804332a1405143a885a682a686a4a9643154506260525342a321421043a8317621a5a175a465426571656194915463725062605240515041a3213270
private theorem box36647_10_gram364_checked : box36647_10_gram364.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram363_left = true :=
  Tree.checkToFrom_close_eq box36647_10_gram364_run (by decide +kernel)

private def box36647_10_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram363_right.bind (run row36647Orientation.signs 8 0x432121a043a842963154a0838043a3425342a061405143a8a465619492549154a06250626052a34242515041))).map Grid.toRows)
private def box36647_10_gram365_run0 : Option (Grid 11) := box36647_10_gram365_run0Rows.map Grid.ofRows
private theorem box36647_10_gram365_run0_eq : (box36647_10_gram363_right.bind (run row36647Orientation.signs 8 0x432121a043a842963154a0838043a3425342a061405143a8a465619492549154a06250626052a34242515041)) = box36647_10_gram365_run0 := by decide +kernel

private def box36647_10_gram365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram365_run0.bind (run row36647Orientation.signs 8 0x432121a043a842963154a0838043a3425342a061405143a8a4656194))).map Grid.toRows)
private def box36647_10_gram365_run8 : Option (Grid 11) := box36647_10_gram365_run8Rows.map Grid.ofRows
private theorem box36647_10_gram365_run8_eq : (box36647_10_gram365_run0.bind (run row36647Orientation.signs 8 0x432121a043a842963154a0838043a3425342a061405143a8a4656194)) = box36647_10_gram365_run8 := by decide +kernel

private def box36647_10_gram365_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram365_run8.bind (run row36647Orientation.signs 6 0x432121a043a842963154a083))).map Grid.toRows)
private def box36647_10_gram365_run16 : Option (Grid 11) := box36647_10_gram365_run16Rows.map Grid.ofRows
private theorem box36647_10_gram365_run16_eq : (box36647_10_gram365_run8.bind (run row36647Orientation.signs 6 0x432121a043a842963154a083)) = box36647_10_gram365_run16 := by decide +kernel

private theorem box36647_10_gram365_run : box36647_10_gram363_right.bind (run row36647Orientation.signs 22 0x432121a043a842963154a0838043a3425342a061405143a8a465619492549154a06250626052a34242515041) = box36647_10_gram365_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x432121a043a842963154a0838043a3425342a061405143a8a465619492549154a06250626052a34242515041 box36647_10_gram365_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x432121a043a842963154a0838043a3425342a061405143a8a4656194 box36647_10_gram365_run8_eq (box36647_10_gram365_run16_eq))

def box36647_10_gram365 : Tree 11 := .close 22 0x432121a043a842963154a0838043a3425342a061405143a8a465619492549154a06250626052a34242515041
private theorem box36647_10_gram365_checked : box36647_10_gram365.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram363_right = true :=
  Tree.checkToFrom_close_eq box36647_10_gram365_run (by decide +kernel)

def box36647_10_gram363 : Tree 11 := .split 26 0x43a85062a32142763176a4657165637260726152704132707496957676a521a5a475a175617571a2a75276a572a5a7657465a265 4 5 (11066392646450) box36647_10_gram364 box36647_10_gram365
private theorem box36647_10_gram363_checked : box36647_10_gram363.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram353_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram363_run box36647_10_gram363_left_eq box36647_10_gram363_right_eq box36647_10_gram364_checked box36647_10_gram365_checked

def box36647_10_gram353 : Tree 11 := .split 5 0x42764296749598649564 5 6 (186420925855643) box36647_10_gram354 box36647_10_gram363
private theorem box36647_10_gram353_checked : box36647_10_gram353.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram341_right = true :=
  Tree.checkToFrom_split_eq box36647_10_gram353_run box36647_10_gram353_left_eq box36647_10_gram353_right_eq box36647_10_gram354_checked box36647_10_gram363_checked

def box36647_10_gram341 : Tree 11 := .split 2 0x40519154 4 6 (-173895602054987) box36647_10_gram342 box36647_10_gram353
theorem box36647_10_gram341_checked : box36647_10_gram341.checkToFrom row36647Orientation.signs (fun _ => false) box36647_10_gram340_left = true :=
  Tree.checkToFrom_split_eq box36647_10_gram341_run box36647_10_gram341_left_eq box36647_10_gram341_right_eq box36647_10_gram342_checked box36647_10_gram353_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
