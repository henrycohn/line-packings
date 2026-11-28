module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

/-! # Gram checks for row 36647 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_6_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram462_right.bind (run row36647Orientation.signs 8 0x615221505062605250626052745171a25062605295a6927642a5a265506276526052))).map Grid.toRows)
private def box36647_6_gram494_run0 : Option (Grid 11) := box36647_6_gram494_run0Rows.map Grid.ofRows
private theorem box36647_6_gram494_run0_eq : (box36647_6_gram462_right.bind (run row36647Orientation.signs 8 0x615221505062605250626052745171a25062605295a6927642a5a265506276526052)) = box36647_6_gram494_run0 := by decide +kernel

private def box36647_6_gram494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram494_run0.bind (run row36647Orientation.signs 8 0x615221505062605250626052745171a25062))).map Grid.toRows)
private def box36647_6_gram494_run8 : Option (Grid 11) := box36647_6_gram494_run8Rows.map Grid.ofRows
private theorem box36647_6_gram494_run8_eq : (box36647_6_gram494_run0.bind (run row36647Orientation.signs 8 0x615221505062605250626052745171a25062)) = box36647_6_gram494_run8 := by decide +kernel

private def box36647_6_gram494_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram494_run8.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_6_gram494_run16 : Option (Grid 11) := box36647_6_gram494_run16Rows.map Grid.ofRows
private theorem box36647_6_gram494_run16_eq : (box36647_6_gram494_run8.bind (run row36647Orientation.signs 1 0x6152)) = box36647_6_gram494_run16 := by decide +kernel

private theorem box36647_6_gram494_run : box36647_6_gram462_right.bind (run row36647Orientation.signs 17 0x615221505062605250626052745171a25062605295a6927642a5a265506276526052) = box36647_6_gram494_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x615221505062605250626052745171a25062605295a6927642a5a265506276526052 box36647_6_gram494_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x615221505062605250626052745171a25062 box36647_6_gram494_run8_eq (box36647_6_gram494_run16_eq))

private def box36647_6_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram494_run16 0 0 4 6 (-146347924167766) false).map Grid.toRows)
private def box36647_6_gram494_left : Option (Grid 11) := box36647_6_gram494_leftRows.map Grid.ofRows
private theorem box36647_6_gram494_left_eq : splitChild? row36647Orientation.signs box36647_6_gram494_run16 0 0 4 6 (-146347924167766) false = box36647_6_gram494_left := by decide +kernel

private def box36647_6_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram494_run16 0 0 4 6 (-146347924167766) true).map Grid.toRows)
private def box36647_6_gram494_right : Option (Grid 11) := box36647_6_gram494_rightRows.map Grid.ofRows
private theorem box36647_6_gram494_right_eq : splitChild? row36647Orientation.signs box36647_6_gram494_run16 0 0 4 6 (-146347924167766) true = box36647_6_gram494_right := by decide +kernel

private def box36647_6_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram494_left.bind (run row36647Orientation.signs 4 0xa496746598648654))).map Grid.toRows)
private def box36647_6_gram495_run0 : Option (Grid 11) := box36647_6_gram495_run0Rows.map Grid.ofRows
private theorem box36647_6_gram495_run0_eq : (box36647_6_gram494_left.bind (run row36647Orientation.signs 4 0xa496746598648654)) = box36647_6_gram495_run0 := by decide +kernel

private theorem box36647_6_gram495_run : box36647_6_gram494_left.bind (run row36647Orientation.signs 4 0xa496746598648654) = box36647_6_gram495_run0 :=
  box36647_6_gram495_run0_eq

private def box36647_6_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram495_run0 0 0 4 5 (120908491555488) false).map Grid.toRows)
private def box36647_6_gram495_left : Option (Grid 11) := box36647_6_gram495_leftRows.map Grid.ofRows
private theorem box36647_6_gram495_left_eq : splitChild? row36647Orientation.signs box36647_6_gram495_run0 0 0 4 5 (120908491555488) false = box36647_6_gram495_left := by decide +kernel

private def box36647_6_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram495_run0 0 0 4 5 (120908491555488) true).map Grid.toRows)
private def box36647_6_gram495_right : Option (Grid 11) := box36647_6_gram495_rightRows.map Grid.ofRows
private theorem box36647_6_gram495_right_eq : splitChild? row36647Orientation.signs box36647_6_gram495_run0 0 0 4 5 (120908491555488) true = box36647_6_gram495_right := by decide +kernel

private def box36647_6_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram495_left.bind (run row36647Orientation.signs 4 0x9154956486547154))).map Grid.toRows)
private def box36647_6_gram496_run0 : Option (Grid 11) := box36647_6_gram496_run0Rows.map Grid.ofRows
private theorem box36647_6_gram496_run0_eq : (box36647_6_gram495_left.bind (run row36647Orientation.signs 4 0x9154956486547154)) = box36647_6_gram496_run0 := by decide +kernel

private theorem box36647_6_gram496_run : box36647_6_gram495_left.bind (run row36647Orientation.signs 4 0x9154956486547154) = box36647_6_gram496_run0 :=
  box36647_6_gram496_run0_eq

private def box36647_6_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram496_run0 0 0 5 6 (171787356780042) false).map Grid.toRows)
private def box36647_6_gram496_left : Option (Grid 11) := box36647_6_gram496_leftRows.map Grid.ofRows
private theorem box36647_6_gram496_left_eq : splitChild? row36647Orientation.signs box36647_6_gram496_run0 0 0 5 6 (171787356780042) false = box36647_6_gram496_left := by decide +kernel

private def box36647_6_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram496_run0 0 0 5 6 (171787356780042) true).map Grid.toRows)
private def box36647_6_gram496_right : Option (Grid 11) := box36647_6_gram496_rightRows.map Grid.ofRows
private theorem box36647_6_gram496_right_eq : splitChild? row36647Orientation.signs box36647_6_gram496_run0 0 0 5 6 (171787356780042) true = box36647_6_gram496_right := by decide +kernel

private def box36647_6_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram496_left.bind (run row36647Orientation.signs 8 0x73617651635153413120321021a963a886a57195619532a431a49154a4929562a4526152a9429542a34292a1a9614251312085a921a943a885a642966194915491a2a4929562a942a34292a1a96142966175a964915443729562a45292a174514296a964915471a29562a452615292a1425142a521a5a265))).map Grid.toRows)
private def box36647_6_gram497_run0 : Option (Grid 11) := box36647_6_gram497_run0Rows.map Grid.ofRows
private theorem box36647_6_gram497_run0_eq : (box36647_6_gram496_left.bind (run row36647Orientation.signs 8 0x73617651635153413120321021a963a886a57195619532a431a49154a4929562a4526152a9429542a34292a1a9614251312085a921a943a885a642966194915491a2a4929562a942a34292a1a96142966175a964915443729562a45292a174514296a964915471a29562a452615292a1425142a521a5a265)) = box36647_6_gram497_run0 := by decide +kernel

private def box36647_6_gram497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram497_run0.bind (run row36647Orientation.signs 8 0x73617651635153413120321021a963a886a57195619532a431a49154a4929562a4526152a9429542a34292a1a9614251312085a921a943a885a642966194915491a2a4929562a942a34292a1a96142966175a964915443729562a45292a174514296a964915471a2))).map Grid.toRows)
private def box36647_6_gram497_run8 : Option (Grid 11) := box36647_6_gram497_run8Rows.map Grid.ofRows
private theorem box36647_6_gram497_run8_eq : (box36647_6_gram497_run0.bind (run row36647Orientation.signs 8 0x73617651635153413120321021a963a886a57195619532a431a49154a4929562a4526152a9429542a34292a1a9614251312085a921a943a885a642966194915491a2a4929562a942a34292a1a96142966175a964915443729562a45292a174514296a964915471a2)) = box36647_6_gram497_run8 := by decide +kernel

private def box36647_6_gram497_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram497_run8.bind (run row36647Orientation.signs 8 0x73617651635153413120321021a963a886a57195619532a431a49154a4929562a4526152a9429542a34292a1a9614251312085a921a943a885a642966194915491a2a4929562a942a34292a1a96142966175a96491544372))).map Grid.toRows)
private def box36647_6_gram497_run16 : Option (Grid 11) := box36647_6_gram497_run16Rows.map Grid.ofRows
private theorem box36647_6_gram497_run16_eq : (box36647_6_gram497_run8.bind (run row36647Orientation.signs 8 0x73617651635153413120321021a963a886a57195619532a431a49154a4929562a4526152a9429542a34292a1a9614251312085a921a943a885a642966194915491a2a4929562a942a34292a1a96142966175a96491544372)) = box36647_6_gram497_run16 := by decide +kernel

private def box36647_6_gram497_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram497_run16.bind (run row36647Orientation.signs 8 0x73617651635153413120321021a963a886a57195619532a431a49154a4929562a4526152a9429542a34292a1a9614251312085a921a943a885a642966194915491a2a4929562a942))).map Grid.toRows)
private def box36647_6_gram497_run24 : Option (Grid 11) := box36647_6_gram497_run24Rows.map Grid.ofRows
private theorem box36647_6_gram497_run24_eq : (box36647_6_gram497_run16.bind (run row36647Orientation.signs 8 0x73617651635153413120321021a963a886a57195619532a431a49154a4929562a4526152a9429542a34292a1a9614251312085a921a943a885a642966194915491a2a4929562a942)) = box36647_6_gram497_run24 := by decide +kernel

private def box36647_6_gram497_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram497_run24.bind (run row36647Orientation.signs 8 0x73617651635153413120321021a963a886a57195619532a431a49154a4929562a4526152a9429542a34292a1a9614251312085a921a943a8))).map Grid.toRows)
private def box36647_6_gram497_run32 : Option (Grid 11) := box36647_6_gram497_run32Rows.map Grid.ofRows
private theorem box36647_6_gram497_run32_eq : (box36647_6_gram497_run24.bind (run row36647Orientation.signs 8 0x73617651635153413120321021a963a886a57195619532a431a49154a4929562a4526152a9429542a34292a1a9614251312085a921a943a8)) = box36647_6_gram497_run32 := by decide +kernel

private def box36647_6_gram497_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram497_run32.bind (run row36647Orientation.signs 8 0x73617651635153413120321021a963a886a57195619532a431a49154a4929562a4526152a9429542))).map Grid.toRows)
private def box36647_6_gram497_run40 : Option (Grid 11) := box36647_6_gram497_run40Rows.map Grid.ofRows
private theorem box36647_6_gram497_run40_eq : (box36647_6_gram497_run32.bind (run row36647Orientation.signs 8 0x73617651635153413120321021a963a886a57195619532a431a49154a4929562a4526152a9429542)) = box36647_6_gram497_run40 := by decide +kernel

private def box36647_6_gram497_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram497_run40.bind (run row36647Orientation.signs 8 0x73617651635153413120321021a963a886a57195619532a4))).map Grid.toRows)
private def box36647_6_gram497_run48 : Option (Grid 11) := box36647_6_gram497_run48Rows.map Grid.ofRows
private theorem box36647_6_gram497_run48_eq : (box36647_6_gram497_run40.bind (run row36647Orientation.signs 8 0x73617651635153413120321021a963a886a57195619532a4)) = box36647_6_gram497_run48 := by decide +kernel

private def box36647_6_gram497_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram497_run48.bind (run row36647Orientation.signs 4 0x7361765163515341))).map Grid.toRows)
private def box36647_6_gram497_run56 : Option (Grid 11) := box36647_6_gram497_run56Rows.map Grid.ofRows
private theorem box36647_6_gram497_run56_eq : (box36647_6_gram497_run48.bind (run row36647Orientation.signs 4 0x7361765163515341)) = box36647_6_gram497_run56 := by decide +kernel

private theorem box36647_6_gram497_run : box36647_6_gram496_left.bind (run row36647Orientation.signs 60 0x73617651635153413120321021a963a886a57195619532a431a49154a4929562a4526152a9429542a34292a1a9614251312085a921a943a885a642966194915491a2a4929562a942a34292a1a96142966175a964915443729562a45292a174514296a964915471a29562a452615292a1425142a521a5a265) = box36647_6_gram497_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0x73617651635153413120321021a963a886a57195619532a431a49154a4929562a4526152a9429542a34292a1a9614251312085a921a943a885a642966194915491a2a4929562a942a34292a1a96142966175a964915443729562a45292a174514296a964915471a29562a452615292a1425142a521a5a265 box36647_6_gram497_run0_eq (run_from_eq row36647Orientation.signs 8 44 0x73617651635153413120321021a963a886a57195619532a431a49154a4929562a4526152a9429542a34292a1a9614251312085a921a943a885a642966194915491a2a4929562a942a34292a1a96142966175a964915443729562a45292a174514296a964915471a2 box36647_6_gram497_run8_eq (run_from_eq row36647Orientation.signs 8 36 0x73617651635153413120321021a963a886a57195619532a431a49154a4929562a4526152a9429542a34292a1a9614251312085a921a943a885a642966194915491a2a4929562a942a34292a1a96142966175a96491544372 box36647_6_gram497_run16_eq (run_from_eq row36647Orientation.signs 8 28 0x73617651635153413120321021a963a886a57195619532a431a49154a4929562a4526152a9429542a34292a1a9614251312085a921a943a885a642966194915491a2a4929562a942 box36647_6_gram497_run24_eq (run_from_eq row36647Orientation.signs 8 20 0x73617651635153413120321021a963a886a57195619532a431a49154a4929562a4526152a9429542a34292a1a9614251312085a921a943a8 box36647_6_gram497_run32_eq (run_from_eq row36647Orientation.signs 8 12 0x73617651635153413120321021a963a886a57195619532a431a49154a4929562a4526152a9429542 box36647_6_gram497_run40_eq (run_from_eq row36647Orientation.signs 8 4 0x73617651635153413120321021a963a886a57195619532a4 box36647_6_gram497_run48_eq (box36647_6_gram497_run56_eq)))))))

def box36647_6_gram497 : Tree 11 := .close 60 0x73617651635153413120321021a963a886a57195619532a431a49154a4929562a4526152a9429542a34292a1a9614251312085a921a943a885a642966194915491a2a4929562a942a34292a1a96142966175a964915443729562a45292a174514296a964915471a29562a452615292a1425142a521a5a265
private theorem box36647_6_gram497_checked : box36647_6_gram497.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram496_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram497_run (by decide +kernel)

private def box36647_6_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram496_right.bind (run row36647Orientation.signs 8 0x964292a1a9614251649742977496a9869276217661757465a26586549154615495627652))).map Grid.toRows)
private def box36647_6_gram498_run0 : Option (Grid 11) := box36647_6_gram498_run0Rows.map Grid.ofRows
private theorem box36647_6_gram498_run0_eq : (box36647_6_gram496_right.bind (run row36647Orientation.signs 8 0x964292a1a9614251649742977496a9869276217661757465a26586549154615495627652)) = box36647_6_gram498_run0 := by decide +kernel

private def box36647_6_gram498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram498_run0.bind (run row36647Orientation.signs 8 0x964292a1a9614251649742977496a98692762176))).map Grid.toRows)
private def box36647_6_gram498_run8 : Option (Grid 11) := box36647_6_gram498_run8Rows.map Grid.ofRows
private theorem box36647_6_gram498_run8_eq : (box36647_6_gram498_run0.bind (run row36647Orientation.signs 8 0x964292a1a9614251649742977496a98692762176)) = box36647_6_gram498_run8 := by decide +kernel

private def box36647_6_gram498_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram498_run8.bind (run row36647Orientation.signs 2 0x964292a1))).map Grid.toRows)
private def box36647_6_gram498_run16 : Option (Grid 11) := box36647_6_gram498_run16Rows.map Grid.ofRows
private theorem box36647_6_gram498_run16_eq : (box36647_6_gram498_run8.bind (run row36647Orientation.signs 2 0x964292a1)) = box36647_6_gram498_run16 := by decide +kernel

private theorem box36647_6_gram498_run : box36647_6_gram496_right.bind (run row36647Orientation.signs 18 0x964292a1a9614251649742977496a9869276217661757465a26586549154615495627652) = box36647_6_gram498_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x964292a1a9614251649742977496a9869276217661757465a26586549154615495627652 box36647_6_gram498_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x964292a1a9614251649742977496a98692762176 box36647_6_gram498_run8_eq (box36647_6_gram498_run16_eq))

def box36647_6_gram498 : Tree 11 := .close 18 0x964292a1a9614251649742977496a9869276217661757465a26586549154615495627652
private theorem box36647_6_gram498_checked : box36647_6_gram498.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram496_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram498_run (by decide +kernel)

def box36647_6_gram496 : Tree 11 := .split 4 0x9154956486547154 5 6 (171787356780042) box36647_6_gram497 box36647_6_gram498
private theorem box36647_6_gram496_checked : box36647_6_gram496.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram495_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram496_run box36647_6_gram496_left_eq box36647_6_gram496_right_eq box36647_6_gram497_checked box36647_6_gram498_checked

private def box36647_6_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram495_right.bind (run row36647Orientation.signs 8 0x65434352534263a14251a34153413120321021a94296927632a431a47694a2549154a492437261729562a45264526152a34292a1a9614251312021a942977496a986927686a561757694a25491547154615471a24372a452429785a67465a2656594956486544251))).map Grid.toRows)
private def box36647_6_gram499_run0 : Option (Grid 11) := box36647_6_gram499_run0Rows.map Grid.ofRows
private theorem box36647_6_gram499_run0_eq : (box36647_6_gram495_right.bind (run row36647Orientation.signs 8 0x65434352534263a14251a34153413120321021a94296927632a431a47694a2549154a492437261729562a45264526152a34292a1a9614251312021a942977496a986927686a561757694a25491547154615471a24372a452429785a67465a2656594956486544251)) = box36647_6_gram499_run0 := by decide +kernel

private def box36647_6_gram499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram499_run0.bind (run row36647Orientation.signs 8 0x65434352534263a14251a34153413120321021a94296927632a431a47694a2549154a492437261729562a45264526152a34292a1a9614251312021a942977496a986927686a561757694a25491547154615471a24372a452))).map Grid.toRows)
private def box36647_6_gram499_run8 : Option (Grid 11) := box36647_6_gram499_run8Rows.map Grid.ofRows
private theorem box36647_6_gram499_run8_eq : (box36647_6_gram499_run0.bind (run row36647Orientation.signs 8 0x65434352534263a14251a34153413120321021a94296927632a431a47694a2549154a492437261729562a45264526152a34292a1a9614251312021a942977496a986927686a561757694a25491547154615471a24372a452)) = box36647_6_gram499_run8 := by decide +kernel

private def box36647_6_gram499_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram499_run8.bind (run row36647Orientation.signs 8 0x65434352534263a14251a34153413120321021a94296927632a431a47694a2549154a492437261729562a45264526152a34292a1a9614251312021a942977496a986927686a56175))).map Grid.toRows)
private def box36647_6_gram499_run16 : Option (Grid 11) := box36647_6_gram499_run16Rows.map Grid.ofRows
private theorem box36647_6_gram499_run16_eq : (box36647_6_gram499_run8.bind (run row36647Orientation.signs 8 0x65434352534263a14251a34153413120321021a94296927632a431a47694a2549154a492437261729562a45264526152a34292a1a9614251312021a942977496a986927686a56175)) = box36647_6_gram499_run16 := by decide +kernel

private def box36647_6_gram499_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram499_run16.bind (run row36647Orientation.signs 8 0x65434352534263a14251a34153413120321021a94296927632a431a47694a2549154a492437261729562a45264526152a34292a1a9614251))).map Grid.toRows)
private def box36647_6_gram499_run24 : Option (Grid 11) := box36647_6_gram499_run24Rows.map Grid.ofRows
private theorem box36647_6_gram499_run24_eq : (box36647_6_gram499_run16.bind (run row36647Orientation.signs 8 0x65434352534263a14251a34153413120321021a94296927632a431a47694a2549154a492437261729562a45264526152a34292a1a9614251)) = box36647_6_gram499_run24 := by decide +kernel

private def box36647_6_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram499_run24.bind (run row36647Orientation.signs 8 0x65434352534263a14251a34153413120321021a94296927632a431a47694a2549154a49243726172))).map Grid.toRows)
private def box36647_6_gram499_run32 : Option (Grid 11) := box36647_6_gram499_run32Rows.map Grid.ofRows
private theorem box36647_6_gram499_run32_eq : (box36647_6_gram499_run24.bind (run row36647Orientation.signs 8 0x65434352534263a14251a34153413120321021a94296927632a431a47694a2549154a49243726172)) = box36647_6_gram499_run32 := by decide +kernel

private def box36647_6_gram499_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram499_run32.bind (run row36647Orientation.signs 8 0x65434352534263a14251a34153413120321021a942969276))).map Grid.toRows)
private def box36647_6_gram499_run40 : Option (Grid 11) := box36647_6_gram499_run40Rows.map Grid.ofRows
private theorem box36647_6_gram499_run40_eq : (box36647_6_gram499_run32.bind (run row36647Orientation.signs 8 0x65434352534263a14251a34153413120321021a942969276)) = box36647_6_gram499_run40 := by decide +kernel

private def box36647_6_gram499_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram499_run40.bind (run row36647Orientation.signs 4 0x65434352534263a1))).map Grid.toRows)
private def box36647_6_gram499_run48 : Option (Grid 11) := box36647_6_gram499_run48Rows.map Grid.ofRows
private theorem box36647_6_gram499_run48_eq : (box36647_6_gram499_run40.bind (run row36647Orientation.signs 4 0x65434352534263a1)) = box36647_6_gram499_run48 := by decide +kernel

private theorem box36647_6_gram499_run : box36647_6_gram495_right.bind (run row36647Orientation.signs 52 0x65434352534263a14251a34153413120321021a94296927632a431a47694a2549154a492437261729562a45264526152a34292a1a9614251312021a942977496a986927686a561757694a25491547154615471a24372a452429785a67465a2656594956486544251) = box36647_6_gram499_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x65434352534263a14251a34153413120321021a94296927632a431a47694a2549154a492437261729562a45264526152a34292a1a9614251312021a942977496a986927686a561757694a25491547154615471a24372a452429785a67465a2656594956486544251 box36647_6_gram499_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x65434352534263a14251a34153413120321021a94296927632a431a47694a2549154a492437261729562a45264526152a34292a1a9614251312021a942977496a986927686a561757694a25491547154615471a24372a452 box36647_6_gram499_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x65434352534263a14251a34153413120321021a94296927632a431a47694a2549154a492437261729562a45264526152a34292a1a9614251312021a942977496a986927686a56175 box36647_6_gram499_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x65434352534263a14251a34153413120321021a94296927632a431a47694a2549154a492437261729562a45264526152a34292a1a9614251 box36647_6_gram499_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x65434352534263a14251a34153413120321021a94296927632a431a47694a2549154a49243726172 box36647_6_gram499_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x65434352534263a14251a34153413120321021a942969276 box36647_6_gram499_run40_eq (box36647_6_gram499_run48_eq))))))

def box36647_6_gram499 : Tree 11 := .close 52 0x65434352534263a14251a34153413120321021a94296927632a431a47694a2549154a492437261729562a45264526152a34292a1a9614251312021a942977496a986927686a561757694a25491547154615471a24372a452429785a67465a2656594956486544251
private theorem box36647_6_gram499_checked : box36647_6_gram499.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram495_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram499_run (by decide +kernel)

def box36647_6_gram495 : Tree 11 := .split 4 0xa496746598648654 4 5 (120908491555488) box36647_6_gram496 box36647_6_gram499
private theorem box36647_6_gram495_checked : box36647_6_gram495.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram494_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram495_run box36647_6_gram495_left_eq box36647_6_gram495_right_eq box36647_6_gram496_checked box36647_6_gram499_checked

private theorem box36647_6_gram500_run : box36647_6_gram494_right.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram494_right :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram494_right

private def box36647_6_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram494_right 0 0 4 5 (120908491555488) false).map Grid.toRows)
private def box36647_6_gram500_left : Option (Grid 11) := box36647_6_gram500_leftRows.map Grid.ofRows
private theorem box36647_6_gram500_left_eq : splitChild? row36647Orientation.signs box36647_6_gram494_right 0 0 4 5 (120908491555488) false = box36647_6_gram500_left := by decide +kernel

private def box36647_6_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram494_right 0 0 4 5 (120908491555488) true).map Grid.toRows)
private def box36647_6_gram500_right : Option (Grid 11) := box36647_6_gram500_rightRows.map Grid.ofRows
private theorem box36647_6_gram500_right_eq : splitChild? row36647Orientation.signs box36647_6_gram494_right 0 0 4 5 (120908491555488) true = box36647_6_gram500_right := by decide +kernel

private def box36647_6_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram500_left.bind (run row36647Orientation.signs 2 0x91544251))).map Grid.toRows)
private def box36647_6_gram501_run0 : Option (Grid 11) := box36647_6_gram501_run0Rows.map Grid.ofRows
private theorem box36647_6_gram501_run0_eq : (box36647_6_gram500_left.bind (run row36647Orientation.signs 2 0x91544251)) = box36647_6_gram501_run0 := by decide +kernel

private theorem box36647_6_gram501_run : box36647_6_gram500_left.bind (run row36647Orientation.signs 2 0x91544251) = box36647_6_gram501_run0 :=
  box36647_6_gram501_run0_eq

private def box36647_6_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram501_run0 0 0 4 6 (-120908491555489) false).map Grid.toRows)
private def box36647_6_gram501_left : Option (Grid 11) := box36647_6_gram501_leftRows.map Grid.ofRows
private theorem box36647_6_gram501_left_eq : splitChild? row36647Orientation.signs box36647_6_gram501_run0 0 0 4 6 (-120908491555489) false = box36647_6_gram501_left := by decide +kernel

private def box36647_6_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram501_run0 0 0 4 6 (-120908491555489) true).map Grid.toRows)
private def box36647_6_gram501_right : Option (Grid 11) := box36647_6_gram501_rightRows.map Grid.ofRows
private theorem box36647_6_gram501_right_eq : splitChild? row36647Orientation.signs box36647_6_gram501_run0 0 0 4 6 (-120908491555489) true = box36647_6_gram501_right := by decide +kernel

private def box36647_6_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram501_left.bind (run row36647Orientation.signs 8 0x9264425121a94296a964a45292a1425121a94296915492a1a9649564))).map Grid.toRows)
private def box36647_6_gram502_run0 : Option (Grid 11) := box36647_6_gram502_run0Rows.map Grid.ofRows
private theorem box36647_6_gram502_run0_eq : (box36647_6_gram501_left.bind (run row36647Orientation.signs 8 0x9264425121a94296a964a45292a1425121a94296915492a1a9649564)) = box36647_6_gram502_run0 := by decide +kernel

private def box36647_6_gram502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram502_run0.bind (run row36647Orientation.signs 6 0x9264425121a94296a964a452))).map Grid.toRows)
private def box36647_6_gram502_run8 : Option (Grid 11) := box36647_6_gram502_run8Rows.map Grid.ofRows
private theorem box36647_6_gram502_run8_eq : (box36647_6_gram502_run0.bind (run row36647Orientation.signs 6 0x9264425121a94296a964a452)) = box36647_6_gram502_run8 := by decide +kernel

private theorem box36647_6_gram502_run : box36647_6_gram501_left.bind (run row36647Orientation.signs 14 0x9264425121a94296a964a45292a1425121a94296915492a1a9649564) = box36647_6_gram502_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x9264425121a94296a964a45292a1425121a94296915492a1a9649564 box36647_6_gram502_run0_eq (box36647_6_gram502_run8_eq)

def box36647_6_gram502 : Tree 11 := .close 14 0x9264425121a94296a964a45292a1425121a94296915492a1a9649564
private theorem box36647_6_gram502_checked : box36647_6_gram502.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram501_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram502_run (by decide +kernel)

private def box36647_6_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram501_right.bind (run row36647Orientation.signs 8 0x7264647276424251429721767694619471547462))).map Grid.toRows)
private def box36647_6_gram503_run0 : Option (Grid 11) := box36647_6_gram503_run0Rows.map Grid.ofRows
private theorem box36647_6_gram503_run0_eq : (box36647_6_gram501_right.bind (run row36647Orientation.signs 8 0x7264647276424251429721767694619471547462)) = box36647_6_gram503_run0 := by decide +kernel

private def box36647_6_gram503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram503_run0.bind (run row36647Orientation.signs 2 0x72646472))).map Grid.toRows)
private def box36647_6_gram503_run8 : Option (Grid 11) := box36647_6_gram503_run8Rows.map Grid.ofRows
private theorem box36647_6_gram503_run8_eq : (box36647_6_gram503_run0.bind (run row36647Orientation.signs 2 0x72646472)) = box36647_6_gram503_run8 := by decide +kernel

private theorem box36647_6_gram503_run : box36647_6_gram501_right.bind (run row36647Orientation.signs 10 0x7264647276424251429721767694619471547462) = box36647_6_gram503_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x7264647276424251429721767694619471547462 box36647_6_gram503_run0_eq (box36647_6_gram503_run8_eq)

def box36647_6_gram503 : Tree 11 := .close 10 0x7264647276424251429721767694619471547462
private theorem box36647_6_gram503_checked : box36647_6_gram503.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram501_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram503_run (by decide +kernel)

def box36647_6_gram501 : Tree 11 := .split 2 0x91544251 4 6 (-120908491555489) box36647_6_gram502 box36647_6_gram503
private theorem box36647_6_gram501_checked : box36647_6_gram501.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram500_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram501_run box36647_6_gram501_left_eq box36647_6_gram501_right_eq box36647_6_gram502_checked box36647_6_gram503_checked

private def box36647_6_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram500_right.bind (run row36647Orientation.signs 8 0x62949264647276424251429692a4769421547462a452425121a4a964a452425121a942969154956292a1a9649154a4517451))).map Grid.toRows)
private def box36647_6_gram504_run0 : Option (Grid 11) := box36647_6_gram504_run0Rows.map Grid.ofRows
private theorem box36647_6_gram504_run0_eq : (box36647_6_gram500_right.bind (run row36647Orientation.signs 8 0x62949264647276424251429692a4769421547462a452425121a4a964a452425121a942969154956292a1a9649154a4517451)) = box36647_6_gram504_run0 := by decide +kernel

private def box36647_6_gram504_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram504_run0.bind (run row36647Orientation.signs 8 0x62949264647276424251429692a4769421547462a452425121a4a964a452425121a9))).map Grid.toRows)
private def box36647_6_gram504_run8 : Option (Grid 11) := box36647_6_gram504_run8Rows.map Grid.ofRows
private theorem box36647_6_gram504_run8_eq : (box36647_6_gram504_run0.bind (run row36647Orientation.signs 8 0x62949264647276424251429692a4769421547462a452425121a4a964a452425121a9)) = box36647_6_gram504_run8 := by decide +kernel

private def box36647_6_gram504_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram504_run8.bind (run row36647Orientation.signs 8 0x62949264647276424251429692a476942154))).map Grid.toRows)
private def box36647_6_gram504_run16 : Option (Grid 11) := box36647_6_gram504_run16Rows.map Grid.ofRows
private theorem box36647_6_gram504_run16_eq : (box36647_6_gram504_run8.bind (run row36647Orientation.signs 8 0x62949264647276424251429692a476942154)) = box36647_6_gram504_run16 := by decide +kernel

private def box36647_6_gram504_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram504_run16.bind (run row36647Orientation.signs 1 0x6294))).map Grid.toRows)
private def box36647_6_gram504_run24 : Option (Grid 11) := box36647_6_gram504_run24Rows.map Grid.ofRows
private theorem box36647_6_gram504_run24_eq : (box36647_6_gram504_run16.bind (run row36647Orientation.signs 1 0x6294)) = box36647_6_gram504_run24 := by decide +kernel

private theorem box36647_6_gram504_run : box36647_6_gram500_right.bind (run row36647Orientation.signs 25 0x62949264647276424251429692a4769421547462a452425121a4a964a452425121a942969154956292a1a9649154a4517451) = box36647_6_gram504_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x62949264647276424251429692a4769421547462a452425121a4a964a452425121a942969154956292a1a9649154a4517451 box36647_6_gram504_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x62949264647276424251429692a4769421547462a452425121a4a964a452425121a9 box36647_6_gram504_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x62949264647276424251429692a476942154 box36647_6_gram504_run16_eq (box36647_6_gram504_run24_eq)))

def box36647_6_gram504 : Tree 11 := .close 25 0x62949264647276424251429692a4769421547462a452425121a4a964a452425121a942969154956292a1a9649154a4517451
private theorem box36647_6_gram504_checked : box36647_6_gram504.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram500_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram504_run (by decide +kernel)

def box36647_6_gram500 : Tree 11 := .split 0 0x0 4 5 (120908491555488) box36647_6_gram501 box36647_6_gram504
private theorem box36647_6_gram500_checked : box36647_6_gram500.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram494_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram500_run box36647_6_gram500_left_eq box36647_6_gram500_right_eq box36647_6_gram501_checked box36647_6_gram504_checked

def box36647_6_gram494 : Tree 11 := .split 17 0x615221505062605250626052745171a25062605295a6927642a5a265506276526052 4 6 (-146347924167766) box36647_6_gram495 box36647_6_gram500
theorem box36647_6_gram494_checked : box36647_6_gram494.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram462_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram494_run box36647_6_gram494_left_eq box36647_6_gram494_right_eq box36647_6_gram495_checked box36647_6_gram500_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
