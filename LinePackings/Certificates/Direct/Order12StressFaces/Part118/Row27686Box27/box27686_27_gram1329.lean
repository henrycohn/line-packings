module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram1329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1328_left.bind (run row27686Orientation.signs 4 0x84939830807387a1))).map Grid.toRows)
private def box27686_27_gram1329_run0 : Option (Grid 12) := box27686_27_gram1329_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1329_run0_eq : (box27686_27_gram1328_left.bind (run row27686Orientation.signs 4 0x84939830807387a1)) = box27686_27_gram1329_run0 := by decide +kernel

private theorem box27686_27_gram1329_run : box27686_27_gram1328_left.bind (run row27686Orientation.signs 4 0x84939830807387a1) = box27686_27_gram1329_run0 :=
  box27686_27_gram1329_run0_eq

private def box27686_27_gram1329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1329_run0 0 0 1 7 (-50603006150099) false).map Grid.toRows)
private def box27686_27_gram1329_left : Option (Grid 12) := box27686_27_gram1329_leftRows.map Grid.ofRows
private theorem box27686_27_gram1329_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1329_run0 0 0 1 7 (-50603006150099) false = box27686_27_gram1329_left := by decide +kernel

private def box27686_27_gram1329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1329_run0 0 0 1 7 (-50603006150099) true).map Grid.toRows)
private def box27686_27_gram1329_right : Option (Grid 12) := box27686_27_gram1329_rightRows.map Grid.ofRows
private theorem box27686_27_gram1329_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1329_run0 0 0 1 7 (-50603006150099) true = box27686_27_gram1329_right := by decide +kernel

private def box27686_27_gram1330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1329_left.bind (run row27686Orientation.signs 15 0x8174817387a184908174408184718490984084a78173807387a1a4717031))).map Grid.toRows)
private def box27686_27_gram1330_run0 : Option (Grid 12) := box27686_27_gram1330_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1330_run0_eq : (box27686_27_gram1329_left.bind (run row27686Orientation.signs 15 0x8174817387a184908174408184718490984084a78173807387a1a4717031)) = box27686_27_gram1330_run0 := by decide +kernel

private theorem box27686_27_gram1330_run : box27686_27_gram1329_left.bind (run row27686Orientation.signs 15 0x8174817387a184908174408184718490984084a78173807387a1a4717031) = box27686_27_gram1330_run0 :=
  box27686_27_gram1330_run0_eq

def box27686_27_gram1330 : Tree 12 := .close 15 0x8174817387a184908174408184718490984084a78173807387a1a4717031
private theorem box27686_27_gram1330_checked : box27686_27_gram1330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1329_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1330_run (by decide +kernel)

private theorem box27686_27_gram1331_run : box27686_27_gram1329_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1329_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1329_right

private def box27686_27_gram1331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1329_right 0 0 3 7 (79414942789378) false).map Grid.toRows)
private def box27686_27_gram1331_left : Option (Grid 12) := box27686_27_gram1331_leftRows.map Grid.ofRows
private theorem box27686_27_gram1331_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1329_right 0 0 3 7 (79414942789378) false = box27686_27_gram1331_left := by decide +kernel

private def box27686_27_gram1331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1329_right 0 0 3 7 (79414942789378) true).map Grid.toRows)
private def box27686_27_gram1331_right : Option (Grid 12) := box27686_27_gram1331_rightRows.map Grid.ofRows
private theorem box27686_27_gram1331_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1329_right 0 0 3 7 (79414942789378) true = box27686_27_gram1331_right := by decide +kernel

private def box27686_27_gram1332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1331_left.bind (run row27686Orientation.signs 3 0x637232707031))).map Grid.toRows)
private def box27686_27_gram1332_run0 : Option (Grid 12) := box27686_27_gram1332_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1332_run0_eq : (box27686_27_gram1331_left.bind (run row27686Orientation.signs 3 0x637232707031)) = box27686_27_gram1332_run0 := by decide +kernel

private theorem box27686_27_gram1332_run : box27686_27_gram1331_left.bind (run row27686Orientation.signs 3 0x637232707031) = box27686_27_gram1332_run0 :=
  box27686_27_gram1332_run0_eq

private def box27686_27_gram1332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1332_run0 0 0 1 10 (39525703556789) false).map Grid.toRows)
private def box27686_27_gram1332_left : Option (Grid 12) := box27686_27_gram1332_leftRows.map Grid.ofRows
private theorem box27686_27_gram1332_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1332_run0 0 0 1 10 (39525703556789) false = box27686_27_gram1332_left := by decide +kernel

private def box27686_27_gram1332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1332_run0 0 0 1 10 (39525703556789) true).map Grid.toRows)
private def box27686_27_gram1332_right : Option (Grid 12) := box27686_27_gram1332_rightRows.map Grid.ofRows
private theorem box27686_27_gram1332_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1332_run0 0 0 1 10 (39525703556789) true = box27686_27_gram1332_right := by decide +kernel

private def box27686_27_gram1333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1332_left.bind (run row27686Orientation.signs 17 0x84909840978384a140818173807387a184a18490983084a78173807387a1a471a451))).map Grid.toRows)
private def box27686_27_gram1333_run0 : Option (Grid 12) := box27686_27_gram1333_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1333_run0_eq : (box27686_27_gram1332_left.bind (run row27686Orientation.signs 17 0x84909840978384a140818173807387a184a18490983084a78173807387a1a471a451)) = box27686_27_gram1333_run0 := by decide +kernel

private theorem box27686_27_gram1333_run : box27686_27_gram1332_left.bind (run row27686Orientation.signs 17 0x84909840978384a140818173807387a184a18490983084a78173807387a1a471a451) = box27686_27_gram1333_run0 :=
  box27686_27_gram1333_run0_eq

private def box27686_27_gram1333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1333_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram1333_left : Option (Grid 12) := box27686_27_gram1333_leftRows.map Grid.ofRows
private theorem box27686_27_gram1333_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1333_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram1333_left := by decide +kernel

private def box27686_27_gram1333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1333_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram1333_right : Option (Grid 12) := box27686_27_gram1333_rightRows.map Grid.ofRows
private theorem box27686_27_gram1333_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1333_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram1333_right := by decide +kernel

private def box27686_27_gram1334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1333_left.bind (run row27686Orientation.signs 12 0x87919741719491748174978391839173817387a184a1a471))).map Grid.toRows)
private def box27686_27_gram1334_run0 : Option (Grid 12) := box27686_27_gram1334_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1334_run0_eq : (box27686_27_gram1333_left.bind (run row27686Orientation.signs 12 0x87919741719491748174978391839173817387a184a1a471)) = box27686_27_gram1334_run0 := by decide +kernel

private theorem box27686_27_gram1334_run : box27686_27_gram1333_left.bind (run row27686Orientation.signs 12 0x87919741719491748174978391839173817387a184a1a471) = box27686_27_gram1334_run0 :=
  box27686_27_gram1334_run0_eq

def box27686_27_gram1334 : Tree 12 := .close 12 0x87919741719491748174978391839173817387a184a1a471
private theorem box27686_27_gram1334_checked : box27686_27_gram1334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1333_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1334_run (by decide +kernel)

private def box27686_27_gram1335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1333_right.bind (run row27686Orientation.signs 32 0xb490b4808072b062608782b6b2858073b25376328541b398b0986387b58685738273527387a184a18541849098408640608764a5b08381738073a653765387a184a140815371a4517541849063703270b3a86087817380737653607287a175a154a1a471a37163717031))).map Grid.toRows)
private def box27686_27_gram1335_run0 : Option (Grid 12) := box27686_27_gram1335_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1335_run0_eq : (box27686_27_gram1333_right.bind (run row27686Orientation.signs 32 0xb490b4808072b062608782b6b2858073b25376328541b398b0986387b58685738273527387a184a18541849098408640608764a5b08381738073a653765387a184a140815371a4517541849063703270b3a86087817380737653607287a175a154a1a471a37163717031)) = box27686_27_gram1335_run0 := by decide +kernel

private def box27686_27_gram1335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1335_run0.bind (run row27686Orientation.signs 21 0xb490b4808072b062608782b6b2858073b25376328541b398b0986387b58685738273527387a184a18541))).map Grid.toRows)
private def box27686_27_gram1335_run32 : Option (Grid 12) := box27686_27_gram1335_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1335_run32_eq : (box27686_27_gram1335_run0.bind (run row27686Orientation.signs 21 0xb490b4808072b062608782b6b2858073b25376328541b398b0986387b58685738273527387a184a18541)) = box27686_27_gram1335_run32 := by decide +kernel

private theorem box27686_27_gram1335_run : box27686_27_gram1333_right.bind (run row27686Orientation.signs 53 0xb490b4808072b062608782b6b2858073b25376328541b398b0986387b58685738273527387a184a18541849098408640608764a5b08381738073a653765387a184a140815371a4517541849063703270b3a86087817380737653607287a175a154a1a471a37163717031) = box27686_27_gram1335_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xb490b4808072b062608782b6b2858073b25376328541b398b0986387b58685738273527387a184a18541849098408640608764a5b08381738073a653765387a184a140815371a4517541849063703270b3a86087817380737653607287a175a154a1a471a37163717031 box27686_27_gram1335_run0_eq (box27686_27_gram1335_run32_eq)

def box27686_27_gram1335 : Tree 12 := .close 53 0xb490b4808072b062608782b6b2858073b25376328541b398b0986387b58685738273527387a184a18541849098408640608764a5b08381738073a653765387a184a140815371a4517541849063703270b3a86087817380737653607287a175a154a1a471a37163717031
private theorem box27686_27_gram1335_checked : box27686_27_gram1335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1333_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1335_run (by decide +kernel)

def box27686_27_gram1333 : Tree 12 := .split 17 0x84909840978384a140818173807387a184a18490983084a78173807387a1a471a451 1 7 (-39416545444152) box27686_27_gram1334 box27686_27_gram1335
private theorem box27686_27_gram1333_checked : box27686_27_gram1333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1332_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1333_run box27686_27_gram1333_left_eq box27686_27_gram1333_right_eq box27686_27_gram1334_checked box27686_27_gram1335_checked

private def box27686_27_gram1336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1332_right.bind (run row27686Orientation.signs 6 0x9783817387a1983081738073))).map Grid.toRows)
private def box27686_27_gram1336_run0 : Option (Grid 12) := box27686_27_gram1336_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1336_run0_eq : (box27686_27_gram1332_right.bind (run row27686Orientation.signs 6 0x9783817387a1983081738073)) = box27686_27_gram1336_run0 := by decide +kernel

private theorem box27686_27_gram1336_run : box27686_27_gram1332_right.bind (run row27686Orientation.signs 6 0x9783817387a1983081738073) = box27686_27_gram1336_run0 :=
  box27686_27_gram1336_run0_eq

private def box27686_27_gram1336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1336_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram1336_left : Option (Grid 12) := box27686_27_gram1336_leftRows.map Grid.ofRows
private theorem box27686_27_gram1336_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1336_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram1336_left := by decide +kernel

private def box27686_27_gram1336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1336_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram1336_right : Option (Grid 12) := box27686_27_gram1336_rightRows.map Grid.ofRows
private theorem box27686_27_gram1336_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1336_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram1336_right := by decide +kernel

private def box27686_27_gram1337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1336_left.bind (run row27686Orientation.signs 11 0x917497839183817387a19871819391749173817387a1))).map Grid.toRows)
private def box27686_27_gram1337_run0 : Option (Grid 12) := box27686_27_gram1337_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1337_run0_eq : (box27686_27_gram1336_left.bind (run row27686Orientation.signs 11 0x917497839183817387a19871819391749173817387a1)) = box27686_27_gram1337_run0 := by decide +kernel

private theorem box27686_27_gram1337_run : box27686_27_gram1336_left.bind (run row27686Orientation.signs 11 0x917497839183817387a19871819391749173817387a1) = box27686_27_gram1337_run0 :=
  box27686_27_gram1337_run0_eq

def box27686_27_gram1337 : Tree 12 := .close 11 0x917497839183817387a19871819391749173817387a1
private theorem box27686_27_gram1337_checked : box27686_27_gram1337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1336_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1337_run (by decide +kernel)

private def box27686_27_gram1338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1336_right.bind (run row27686Orientation.signs 32 0x63877632638776326387763263706387608776326387765363708640608764a5a6537653408184906370984060878073765387a184a1408184906370984060878173765387a184a14081849063706087817380737653637287a184a185715471537132706375847381737653607287a175a1a471a371437140717031))).map Grid.toRows)
private def box27686_27_gram1338_run0 : Option (Grid 12) := box27686_27_gram1338_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1338_run0_eq : (box27686_27_gram1336_right.bind (run row27686Orientation.signs 32 0x63877632638776326387763263706387608776326387765363708640608764a5a6537653408184906370984060878073765387a184a1408184906370984060878173765387a184a14081849063706087817380737653637287a184a185715471537132706375847381737653607287a175a1a471a371437140717031)) = box27686_27_gram1338_run0 := by decide +kernel

private def box27686_27_gram1338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1338_run0.bind (run row27686Orientation.signs 30 0x63877632638776326387763263706387608776326387765363708640608764a5a6537653408184906370984060878073765387a184a1408184906370))).map Grid.toRows)
private def box27686_27_gram1338_run32 : Option (Grid 12) := box27686_27_gram1338_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1338_run32_eq : (box27686_27_gram1338_run0.bind (run row27686Orientation.signs 30 0x63877632638776326387763263706387608776326387765363708640608764a5a6537653408184906370984060878073765387a184a1408184906370)) = box27686_27_gram1338_run32 := by decide +kernel

private theorem box27686_27_gram1338_run : box27686_27_gram1336_right.bind (run row27686Orientation.signs 62 0x63877632638776326387763263706387608776326387765363708640608764a5a6537653408184906370984060878073765387a184a1408184906370984060878173765387a184a14081849063706087817380737653637287a184a185715471537132706375847381737653607287a175a1a471a371437140717031) = box27686_27_gram1338_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x63877632638776326387763263706387608776326387765363708640608764a5a6537653408184906370984060878073765387a184a1408184906370984060878173765387a184a14081849063706087817380737653637287a184a185715471537132706375847381737653607287a175a1a471a371437140717031 box27686_27_gram1338_run0_eq (box27686_27_gram1338_run32_eq)

private def box27686_27_gram1338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1338_run32 0 0 3 7 (73526531741824) false).map Grid.toRows)
private def box27686_27_gram1338_left : Option (Grid 12) := box27686_27_gram1338_leftRows.map Grid.ofRows
private theorem box27686_27_gram1338_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1338_run32 0 0 3 7 (73526531741824) false = box27686_27_gram1338_left := by decide +kernel

private def box27686_27_gram1338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1338_run32 0 0 3 7 (73526531741824) true).map Grid.toRows)
private def box27686_27_gram1338_right : Option (Grid 12) := box27686_27_gram1338_rightRows.map Grid.ofRows
private theorem box27686_27_gram1338_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1338_run32 0 0 3 7 (73526531741824) true = box27686_27_gram1338_right := by decide +kernel

private def box27686_27_gram1339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1338_left.bind (run row27686Orientation.signs 32 0xba65b593ba839573b382a382a672b3627632a271827132715321213063203210638732872187608782b6b28595749783867385738273817321735263b253763287a185a16387b58686738173763287a163703270b3a863875273817360727632a37170313270))).map Grid.toRows)
private def box27686_27_gram1339_run0 : Option (Grid 12) := box27686_27_gram1339_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1339_run0_eq : (box27686_27_gram1338_left.bind (run row27686Orientation.signs 32 0xba65b593ba839573b382a382a672b3627632a271827132715321213063203210638732872187608782b6b28595749783867385738273817321735263b253763287a185a16387b58686738173763287a163703270b3a863875273817360727632a37170313270)) = box27686_27_gram1339_run0 := by decide +kernel

private def box27686_27_gram1339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1339_run0.bind (run row27686Orientation.signs 19 0xba65b593ba839573b382a382a672b3627632a271827132715321213063203210638732872187))).map Grid.toRows)
private def box27686_27_gram1339_run32 : Option (Grid 12) := box27686_27_gram1339_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1339_run32_eq : (box27686_27_gram1339_run0.bind (run row27686Orientation.signs 19 0xba65b593ba839573b382a382a672b3627632a271827132715321213063203210638732872187)) = box27686_27_gram1339_run32 := by decide +kernel

private theorem box27686_27_gram1339_run : box27686_27_gram1338_left.bind (run row27686Orientation.signs 51 0xba65b593ba839573b382a382a672b3627632a271827132715321213063203210638732872187608782b6b28595749783867385738273817321735263b253763287a185a16387b58686738173763287a163703270b3a863875273817360727632a37170313270) = box27686_27_gram1339_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xba65b593ba839573b382a382a672b3627632a271827132715321213063203210638732872187608782b6b28595749783867385738273817321735263b253763287a185a16387b58686738173763287a163703270b3a863875273817360727632a37170313270 box27686_27_gram1339_run0_eq (box27686_27_gram1339_run32_eq)

def box27686_27_gram1339 : Tree 12 := .close 51 0xba65b593ba839573b382a382a672b3627632a271827132715321213063203210638732872187608782b6b28595749783867385738273817321735263b253763287a185a16387b58686738173763287a163703270b3a863875273817360727632a37170313270
private theorem box27686_27_gram1339_checked : box27686_27_gram1339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1338_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1339_run (by decide +kernel)

private def box27686_27_gram1340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1338_right.bind (run row27686Orientation.signs 32 0x80b990b8807370828072b06287a19840608782b6b285867385738273527381738073b253763287a185a184a1408163703270b3a86387b586867385735273817360727632a3715371703163703270))).map Grid.toRows)
private def box27686_27_gram1340_run0 : Option (Grid 12) := box27686_27_gram1340_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1340_run0_eq : (box27686_27_gram1338_right.bind (run row27686Orientation.signs 32 0x80b990b8807370828072b06287a19840608782b6b285867385738273527381738073b253763287a185a184a1408163703270b3a86387b586867385735273817360727632a3715371703163703270)) = box27686_27_gram1340_run0 := by decide +kernel

private def box27686_27_gram1340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1340_run0.bind (run row27686Orientation.signs 7 0x80b990b8807370828072b06287a1))).map Grid.toRows)
private def box27686_27_gram1340_run32 : Option (Grid 12) := box27686_27_gram1340_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1340_run32_eq : (box27686_27_gram1340_run0.bind (run row27686Orientation.signs 7 0x80b990b8807370828072b06287a1)) = box27686_27_gram1340_run32 := by decide +kernel

private theorem box27686_27_gram1340_run : box27686_27_gram1338_right.bind (run row27686Orientation.signs 39 0x80b990b8807370828072b06287a19840608782b6b285867385738273527381738073b253763287a185a184a1408163703270b3a86387b586867385735273817360727632a3715371703163703270) = box27686_27_gram1340_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x80b990b8807370828072b06287a19840608782b6b285867385738273527381738073b253763287a185a184a1408163703270b3a86387b586867385735273817360727632a3715371703163703270 box27686_27_gram1340_run0_eq (box27686_27_gram1340_run32_eq)

def box27686_27_gram1340 : Tree 12 := .close 39 0x80b990b8807370828072b06287a19840608782b6b285867385738273527381738073b253763287a185a184a1408163703270b3a86387b586867385735273817360727632a3715371703163703270
private theorem box27686_27_gram1340_checked : box27686_27_gram1340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1338_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1340_run (by decide +kernel)

def box27686_27_gram1338 : Tree 12 := .split 62 0x63877632638776326387763263706387608776326387765363708640608764a5a6537653408184906370984060878073765387a184a1408184906370984060878173765387a184a14081849063706087817380737653637287a184a185715471537132706375847381737653607287a175a1a471a371437140717031 3 7 (73526531741824) box27686_27_gram1339 box27686_27_gram1340
private theorem box27686_27_gram1338_checked : box27686_27_gram1338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1336_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1338_run box27686_27_gram1338_left_eq box27686_27_gram1338_right_eq box27686_27_gram1339_checked box27686_27_gram1340_checked

def box27686_27_gram1336 : Tree 12 := .split 6 0x9783817387a1983081738073 1 7 (-39416545444152) box27686_27_gram1337 box27686_27_gram1338
private theorem box27686_27_gram1336_checked : box27686_27_gram1336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1332_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1336_run box27686_27_gram1336_left_eq box27686_27_gram1336_right_eq box27686_27_gram1337_checked box27686_27_gram1338_checked

def box27686_27_gram1332 : Tree 12 := .split 3 0x637232707031 1 10 (39525703556789) box27686_27_gram1333 box27686_27_gram1336
private theorem box27686_27_gram1332_checked : box27686_27_gram1332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1331_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1332_run box27686_27_gram1332_left_eq box27686_27_gram1332_right_eq box27686_27_gram1333_checked box27686_27_gram1336_checked

private def box27686_27_gram1341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1331_right.bind (run row27686Orientation.signs 3 0x327043717031))).map Grid.toRows)
private def box27686_27_gram1341_run0 : Option (Grid 12) := box27686_27_gram1341_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1341_run0_eq : (box27686_27_gram1331_right.bind (run row27686Orientation.signs 3 0x327043717031)) = box27686_27_gram1341_run0 := by decide +kernel

private theorem box27686_27_gram1341_run : box27686_27_gram1331_right.bind (run row27686Orientation.signs 3 0x327043717031) = box27686_27_gram1341_run0 :=
  box27686_27_gram1341_run0_eq

private def box27686_27_gram1341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1341_run0 0 0 1 10 (39525703556789) false).map Grid.toRows)
private def box27686_27_gram1341_left : Option (Grid 12) := box27686_27_gram1341_leftRows.map Grid.ofRows
private theorem box27686_27_gram1341_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1341_run0 0 0 1 10 (39525703556789) false = box27686_27_gram1341_left := by decide +kernel

private def box27686_27_gram1341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1341_run0 0 0 1 10 (39525703556789) true).map Grid.toRows)
private def box27686_27_gram1341_right : Option (Grid 12) := box27686_27_gram1341_rightRows.map Grid.ofRows
private theorem box27686_27_gram1341_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1341_run0 0 0 1 10 (39525703556789) true = box27686_27_gram1341_right := by decide +kernel

private def box27686_27_gram1342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1341_left.bind (run row27686Orientation.signs 24 0x978391838490984091738173637287a140819783b08384a184909830b3a884a781738073765387a175a1a471a371a451))).map Grid.toRows)
private def box27686_27_gram1342_run0 : Option (Grid 12) := box27686_27_gram1342_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1342_run0_eq : (box27686_27_gram1341_left.bind (run row27686Orientation.signs 24 0x978391838490984091738173637287a140819783b08384a184909830b3a884a781738073765387a175a1a471a371a451)) = box27686_27_gram1342_run0 := by decide +kernel

private theorem box27686_27_gram1342_run : box27686_27_gram1341_left.bind (run row27686Orientation.signs 24 0x978391838490984091738173637287a140819783b08384a184909830b3a884a781738073765387a175a1a471a371a451) = box27686_27_gram1342_run0 :=
  box27686_27_gram1342_run0_eq

private def box27686_27_gram1342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1342_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram1342_left : Option (Grid 12) := box27686_27_gram1342_leftRows.map Grid.ofRows
private theorem box27686_27_gram1342_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1342_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram1342_left := by decide +kernel

private def box27686_27_gram1342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1342_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram1342_right : Option (Grid 12) := box27686_27_gram1342_rightRows.map Grid.ofRows
private theorem box27686_27_gram1342_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1342_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram1342_right := by decide +kernel

private def box27686_27_gram1343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1342_left.bind (run row27686Orientation.signs 12 0x9781987197417194917481749183817387a184a1a4719741))).map Grid.toRows)
private def box27686_27_gram1343_run0 : Option (Grid 12) := box27686_27_gram1343_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1343_run0_eq : (box27686_27_gram1342_left.bind (run row27686Orientation.signs 12 0x9781987197417194917481749183817387a184a1a4719741)) = box27686_27_gram1343_run0 := by decide +kernel

private theorem box27686_27_gram1343_run : box27686_27_gram1342_left.bind (run row27686Orientation.signs 12 0x9781987197417194917481749183817387a184a1a4719741) = box27686_27_gram1343_run0 :=
  box27686_27_gram1343_run0_eq

def box27686_27_gram1343 : Tree 12 := .close 12 0x9781987197417194917481749183817387a184a1a4719741
private theorem box27686_27_gram1343_checked : box27686_27_gram1343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1342_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1343_run (by decide +kernel)

private def box27686_27_gram1344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1342_right.bind (run row27686Orientation.signs 32 0xb490b48090b8b098807370828072b06284a140819840608782b6b285b25376326387b58685938573827352738173763295a184a140815371a4518640b3986387608764a5a65376537541849086706370327098406087a974957480737653607287a175a154a1a471a3716371537175417031))).map Grid.toRows)
private def box27686_27_gram1344_run0 : Option (Grid 12) := box27686_27_gram1344_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1344_run0_eq : (box27686_27_gram1342_right.bind (run row27686Orientation.signs 32 0xb490b48090b8b098807370828072b06284a140819840608782b6b285b25376326387b58685938573827352738173763295a184a140815371a4518640b3986387608764a5a65376537541849086706370327098406087a974957480737653607287a175a154a1a471a3716371537175417031)) = box27686_27_gram1344_run0 := by decide +kernel

private def box27686_27_gram1344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1344_run0.bind (run row27686Orientation.signs 25 0xb490b48090b8b098807370828072b06284a140819840608782b6b285b25376326387b58685938573827352738173763295a1))).map Grid.toRows)
private def box27686_27_gram1344_run32 : Option (Grid 12) := box27686_27_gram1344_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1344_run32_eq : (box27686_27_gram1344_run0.bind (run row27686Orientation.signs 25 0xb490b48090b8b098807370828072b06284a140819840608782b6b285b25376326387b58685938573827352738173763295a1)) = box27686_27_gram1344_run32 := by decide +kernel

private theorem box27686_27_gram1344_run : box27686_27_gram1342_right.bind (run row27686Orientation.signs 57 0xb490b48090b8b098807370828072b06284a140819840608782b6b285b25376326387b58685938573827352738173763295a184a140815371a4518640b3986387608764a5a65376537541849086706370327098406087a974957480737653607287a175a154a1a471a3716371537175417031) = box27686_27_gram1344_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xb490b48090b8b098807370828072b06284a140819840608782b6b285b25376326387b58685938573827352738173763295a184a140815371a4518640b3986387608764a5a65376537541849086706370327098406087a974957480737653607287a175a154a1a471a3716371537175417031 box27686_27_gram1344_run0_eq (box27686_27_gram1344_run32_eq)

def box27686_27_gram1344 : Tree 12 := .close 57 0xb490b48090b8b098807370828072b06284a140819840608782b6b285b25376326387b58685938573827352738173763295a184a140815371a4518640b3986387608764a5a65376537541849086706370327098406087a974957480737653607287a175a154a1a471a3716371537175417031
private theorem box27686_27_gram1344_checked : box27686_27_gram1344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1342_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1344_run (by decide +kernel)

def box27686_27_gram1342 : Tree 12 := .split 24 0x978391838490984091738173637287a140819783b08384a184909830b3a884a781738073765387a175a1a471a371a451 1 7 (-39416545444152) box27686_27_gram1343 box27686_27_gram1344
private theorem box27686_27_gram1342_checked : box27686_27_gram1342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1341_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1342_run box27686_27_gram1342_left_eq box27686_27_gram1342_right_eq box27686_27_gram1343_checked box27686_27_gram1344_checked

private def box27686_27_gram1345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1341_right.bind (run row27686Orientation.signs 10 0x6372978384737653637287a198308173807375a1))).map Grid.toRows)
private def box27686_27_gram1345_run0 : Option (Grid 12) := box27686_27_gram1345_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1345_run0_eq : (box27686_27_gram1341_right.bind (run row27686Orientation.signs 10 0x6372978384737653637287a198308173807375a1)) = box27686_27_gram1345_run0 := by decide +kernel

private theorem box27686_27_gram1345_run : box27686_27_gram1341_right.bind (run row27686Orientation.signs 10 0x6372978384737653637287a198308173807375a1) = box27686_27_gram1345_run0 :=
  box27686_27_gram1345_run0_eq

private def box27686_27_gram1345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1345_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram1345_left : Option (Grid 12) := box27686_27_gram1345_leftRows.map Grid.ofRows
private theorem box27686_27_gram1345_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1345_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram1345_left := by decide +kernel

private def box27686_27_gram1345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1345_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram1345_right : Option (Grid 12) := box27686_27_gram1345_rightRows.map Grid.ofRows
private theorem box27686_27_gram1345_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1345_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram1345_right := by decide +kernel

private def box27686_27_gram1346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1345_left.bind (run row27686Orientation.signs 24 0x87a18741849098407194917481939783817387a1408198718471903184909174918391738173807387a184a1a4717031))).map Grid.toRows)
private def box27686_27_gram1346_run0 : Option (Grid 12) := box27686_27_gram1346_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1346_run0_eq : (box27686_27_gram1345_left.bind (run row27686Orientation.signs 24 0x87a18741849098407194917481939783817387a1408198718471903184909174918391738173807387a184a1a4717031)) = box27686_27_gram1346_run0 := by decide +kernel

private theorem box27686_27_gram1346_run : box27686_27_gram1345_left.bind (run row27686Orientation.signs 24 0x87a18741849098407194917481939783817387a1408198718471903184909174918391738173807387a184a1a4717031) = box27686_27_gram1346_run0 :=
  box27686_27_gram1346_run0_eq

def box27686_27_gram1346 : Tree 12 := .close 24 0x87a18741849098407194917481939783817387a1408198718471903184909174918391738173807387a184a1a4717031
private theorem box27686_27_gram1346_checked : box27686_27_gram1346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1345_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1346_run (by decide +kernel)

private def box27686_27_gram1347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1345_right.bind (run row27686Orientation.signs 27 0x84909840608764a5a653765340816370763287a184a1547153718490637032706375817380737653607287a175a1a471a37153717031))).map Grid.toRows)
private def box27686_27_gram1347_run0 : Option (Grid 12) := box27686_27_gram1347_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1347_run0_eq : (box27686_27_gram1345_right.bind (run row27686Orientation.signs 27 0x84909840608764a5a653765340816370763287a184a1547153718490637032706375817380737653607287a175a1a471a37153717031)) = box27686_27_gram1347_run0 := by decide +kernel

private theorem box27686_27_gram1347_run : box27686_27_gram1345_right.bind (run row27686Orientation.signs 27 0x84909840608764a5a653765340816370763287a184a1547153718490637032706375817380737653607287a175a1a471a37153717031) = box27686_27_gram1347_run0 :=
  box27686_27_gram1347_run0_eq

private def box27686_27_gram1347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1347_run0 0 0 3 7 (85303353836932) false).map Grid.toRows)
private def box27686_27_gram1347_left : Option (Grid 12) := box27686_27_gram1347_leftRows.map Grid.ofRows
private theorem box27686_27_gram1347_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1347_run0 0 0 3 7 (85303353836932) false = box27686_27_gram1347_left := by decide +kernel

private def box27686_27_gram1347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1347_run0 0 0 3 7 (85303353836932) true).map Grid.toRows)
private def box27686_27_gram1347_right : Option (Grid 12) := box27686_27_gram1347_rightRows.map Grid.ofRows
private theorem box27686_27_gram1347_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1347_run0 0 0 3 7 (85303353836932) true = box27686_27_gram1347_right := by decide +kernel

private def box27686_27_gram1348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1347_left.bind (run row27686Orientation.signs 32 0x873080b990b8807370828072b06287a19840608782b6b28586738573827381738073b253763287a185a184a16387b58685738173763287a1408184906370984086406387608764a5527381738073a653763287a184a1408163703270b3a86387817376536072a671a3715371703163708640))).map Grid.toRows)
private def box27686_27_gram1348_run0 : Option (Grid 12) := box27686_27_gram1348_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1348_run0_eq : (box27686_27_gram1347_left.bind (run row27686Orientation.signs 32 0x873080b990b8807370828072b06287a19840608782b6b28586738573827381738073b253763287a185a184a16387b58685738173763287a1408184906370984086406387608764a5527381738073a653763287a184a1408163703270b3a86387817376536072a671a3715371703163708640)) = box27686_27_gram1348_run0 := by decide +kernel

private def box27686_27_gram1348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1348_run0.bind (run row27686Orientation.signs 25 0x873080b990b8807370828072b06287a19840608782b6b28586738573827381738073b253763287a185a184a16387b5868573))).map Grid.toRows)
private def box27686_27_gram1348_run32 : Option (Grid 12) := box27686_27_gram1348_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1348_run32_eq : (box27686_27_gram1348_run0.bind (run row27686Orientation.signs 25 0x873080b990b8807370828072b06287a19840608782b6b28586738573827381738073b253763287a185a184a16387b5868573)) = box27686_27_gram1348_run32 := by decide +kernel

private theorem box27686_27_gram1348_run : box27686_27_gram1347_left.bind (run row27686Orientation.signs 57 0x873080b990b8807370828072b06287a19840608782b6b28586738573827381738073b253763287a185a184a16387b58685738173763287a1408184906370984086406387608764a5527381738073a653763287a184a1408163703270b3a86387817376536072a671a3715371703163708640) = box27686_27_gram1348_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x873080b990b8807370828072b06287a19840608782b6b28586738573827381738073b253763287a185a184a16387b58685738173763287a1408184906370984086406387608764a5527381738073a653763287a184a1408163703270b3a86387817376536072a671a3715371703163708640 box27686_27_gram1348_run0_eq (box27686_27_gram1348_run32_eq)

def box27686_27_gram1348 : Tree 12 := .close 57 0x873080b990b8807370828072b06287a19840608782b6b28586738573827381738073b253763287a185a184a16387b58685738173763287a1408184906370984086406387608764a5527381738073a653763287a184a1408163703270b3a86387817376536072a671a3715371703163708640
private theorem box27686_27_gram1348_checked : box27686_27_gram1348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1347_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1348_run (by decide +kernel)

private def box27686_27_gram1349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1347_right.bind (run row27686Orientation.signs 32 0xb490b48080b990b880737082b06287a184a14081b098608782b6b2858573827381737632638782b68073b25376326387b586763287a185a184906370864063a8608764a5b0838573527381738073a653763287a184a14081a671857184906370327086409830b3a8608764a5817361738073a65376536072a671a371537170316370))).map Grid.toRows)
private def box27686_27_gram1349_run0 : Option (Grid 12) := box27686_27_gram1349_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1349_run0_eq : (box27686_27_gram1347_right.bind (run row27686Orientation.signs 32 0xb490b48080b990b880737082b06287a184a14081b098608782b6b2858573827381737632638782b68073b25376326387b586763287a185a184906370864063a8608764a5b0838573527381738073a653763287a184a14081a671857184906370327086409830b3a8608764a5817361738073a65376536072a671a371537170316370)) = box27686_27_gram1349_run0 := by decide +kernel

private def box27686_27_gram1349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1349_run0.bind (run row27686Orientation.signs 32 0xb490b48080b990b880737082b06287a184a14081b098608782b6b2858573827381737632638782b68073b25376326387b586763287a185a184906370864063a86087))).map Grid.toRows)
private def box27686_27_gram1349_run32 : Option (Grid 12) := box27686_27_gram1349_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1349_run32_eq : (box27686_27_gram1349_run0.bind (run row27686Orientation.signs 32 0xb490b48080b990b880737082b06287a184a14081b098608782b6b2858573827381737632638782b68073b25376326387b586763287a185a184906370864063a86087)) = box27686_27_gram1349_run32 := by decide +kernel

private def box27686_27_gram1349_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1349_run32.bind (run row27686Orientation.signs 1 0xb490))).map Grid.toRows)
private def box27686_27_gram1349_run64 : Option (Grid 12) := box27686_27_gram1349_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1349_run64_eq : (box27686_27_gram1349_run32.bind (run row27686Orientation.signs 1 0xb490)) = box27686_27_gram1349_run64 := by decide +kernel

private theorem box27686_27_gram1349_run : box27686_27_gram1347_right.bind (run row27686Orientation.signs 65 0xb490b48080b990b880737082b06287a184a14081b098608782b6b2858573827381737632638782b68073b25376326387b586763287a185a184906370864063a8608764a5b0838573527381738073a653763287a184a14081a671857184906370327086409830b3a8608764a5817361738073a65376536072a671a371537170316370) = box27686_27_gram1349_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xb490b48080b990b880737082b06287a184a14081b098608782b6b2858573827381737632638782b68073b25376326387b586763287a185a184906370864063a8608764a5b0838573527381738073a653763287a184a14081a671857184906370327086409830b3a8608764a5817361738073a65376536072a671a371537170316370 box27686_27_gram1349_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xb490b48080b990b880737082b06287a184a14081b098608782b6b2858573827381737632638782b68073b25376326387b586763287a185a184906370864063a86087 box27686_27_gram1349_run32_eq (box27686_27_gram1349_run64_eq))

def box27686_27_gram1349 : Tree 12 := .close 65 0xb490b48080b990b880737082b06287a184a14081b098608782b6b2858573827381737632638782b68073b25376326387b586763287a185a184906370864063a8608764a5b0838573527381738073a653763287a184a14081a671857184906370327086409830b3a8608764a5817361738073a65376536072a671a371537170316370
private theorem box27686_27_gram1349_checked : box27686_27_gram1349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1347_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1349_run (by decide +kernel)

def box27686_27_gram1347 : Tree 12 := .split 27 0x84909840608764a5a653765340816370763287a184a1547153718490637032706375817380737653607287a175a1a471a37153717031 3 7 (85303353836932) box27686_27_gram1348 box27686_27_gram1349
private theorem box27686_27_gram1347_checked : box27686_27_gram1347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1345_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1347_run box27686_27_gram1347_left_eq box27686_27_gram1347_right_eq box27686_27_gram1348_checked box27686_27_gram1349_checked

def box27686_27_gram1345 : Tree 12 := .split 10 0x6372978384737653637287a198308173807375a1 1 7 (-39416545444152) box27686_27_gram1346 box27686_27_gram1347
private theorem box27686_27_gram1345_checked : box27686_27_gram1345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1341_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1345_run box27686_27_gram1345_left_eq box27686_27_gram1345_right_eq box27686_27_gram1346_checked box27686_27_gram1347_checked

def box27686_27_gram1341 : Tree 12 := .split 3 0x327043717031 1 10 (39525703556789) box27686_27_gram1342 box27686_27_gram1345
private theorem box27686_27_gram1341_checked : box27686_27_gram1341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1331_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1341_run box27686_27_gram1341_left_eq box27686_27_gram1341_right_eq box27686_27_gram1342_checked box27686_27_gram1345_checked

def box27686_27_gram1331 : Tree 12 := .split 0 0x0 3 7 (79414942789378) box27686_27_gram1332 box27686_27_gram1341
private theorem box27686_27_gram1331_checked : box27686_27_gram1331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1329_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1331_run box27686_27_gram1331_left_eq box27686_27_gram1331_right_eq box27686_27_gram1332_checked box27686_27_gram1341_checked

def box27686_27_gram1329 : Tree 12 := .split 4 0x84939830807387a1 1 7 (-50603006150099) box27686_27_gram1330 box27686_27_gram1331
theorem box27686_27_gram1329_checked : box27686_27_gram1329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1328_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1329_run box27686_27_gram1329_left_eq box27686_27_gram1329_right_eq box27686_27_gram1330_checked box27686_27_gram1331_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
