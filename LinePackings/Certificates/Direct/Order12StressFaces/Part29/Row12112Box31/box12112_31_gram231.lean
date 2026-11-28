module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram201_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_31_gram231_run0 : Option (Grid 12) := box12112_31_gram231_run0Rows.map Grid.ofRows
private theorem box12112_31_gram231_run0_eq : (box12112_31_gram201_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_31_gram231_run0 := by decide +kernel

private theorem box12112_31_gram231_run : box12112_31_gram201_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_31_gram231_run0 :=
  box12112_31_gram231_run0_eq

private def box12112_31_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram231_run0 0 0 2 8 (-153676122173987) false).map Grid.toRows)
private def box12112_31_gram231_left : Option (Grid 12) := box12112_31_gram231_leftRows.map Grid.ofRows
private theorem box12112_31_gram231_left_eq : splitChild? row12112Orientation.signs box12112_31_gram231_run0 0 0 2 8 (-153676122173987) false = box12112_31_gram231_left := by decide +kernel

private def box12112_31_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram231_run0 0 0 2 8 (-153676122173987) true).map Grid.toRows)
private def box12112_31_gram231_right : Option (Grid 12) := box12112_31_gram231_rightRows.map Grid.ofRows
private theorem box12112_31_gram231_right_eq : splitChild? row12112Orientation.signs box12112_31_gram231_run0 0 0 2 8 (-153676122173987) true = box12112_31_gram231_right := by decide +kernel

private def box12112_31_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram231_left.bind (run row12112Orientation.signs 19 0x9172b387928672858673b863b26375327132b3877285b8637532b387a2857283b86350828632))).map Grid.toRows)
private def box12112_31_gram232_run0 : Option (Grid 12) := box12112_31_gram232_run0Rows.map Grid.ofRows
private theorem box12112_31_gram232_run0_eq : (box12112_31_gram231_left.bind (run row12112Orientation.signs 19 0x9172b387928672858673b863b26375327132b3877285b8637532b387a2857283b86350828632)) = box12112_31_gram232_run0 := by decide +kernel

private theorem box12112_31_gram232_run : box12112_31_gram231_left.bind (run row12112Orientation.signs 19 0x9172b387928672858673b863b26375327132b3877285b8637532b387a2857283b86350828632) = box12112_31_gram232_run0 :=
  box12112_31_gram232_run0_eq

private def box12112_31_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram232_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram232_left : Option (Grid 12) := box12112_31_gram232_leftRows.map Grid.ofRows
private theorem box12112_31_gram232_left_eq : splitChild? row12112Orientation.signs box12112_31_gram232_run0 0 0 2 3 (36331608302049) false = box12112_31_gram232_left := by decide +kernel

private def box12112_31_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram232_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram232_right : Option (Grid 12) := box12112_31_gram232_rightRows.map Grid.ofRows
private theorem box12112_31_gram232_right_eq : splitChild? row12112Orientation.signs box12112_31_gram232_run0 0 0 2 3 (36331608302049) true = box12112_31_gram232_right := by decide +kernel

private def box12112_31_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram232_left.bind (run row12112Orientation.signs 4 0x7283865265322130))).map Grid.toRows)
private def box12112_31_gram233_run0 : Option (Grid 12) := box12112_31_gram233_run0Rows.map Grid.ofRows
private theorem box12112_31_gram233_run0_eq : (box12112_31_gram232_left.bind (run row12112Orientation.signs 4 0x7283865265322130)) = box12112_31_gram233_run0 := by decide +kernel

private theorem box12112_31_gram233_run : box12112_31_gram232_left.bind (run row12112Orientation.signs 4 0x7283865265322130) = box12112_31_gram233_run0 :=
  box12112_31_gram233_run0_eq

private def box12112_31_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram233_run0 0 0 3 6 (-7054349415458) false).map Grid.toRows)
private def box12112_31_gram233_left : Option (Grid 12) := box12112_31_gram233_leftRows.map Grid.ofRows
private theorem box12112_31_gram233_left_eq : splitChild? row12112Orientation.signs box12112_31_gram233_run0 0 0 3 6 (-7054349415458) false = box12112_31_gram233_left := by decide +kernel

private def box12112_31_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram233_run0 0 0 3 6 (-7054349415458) true).map Grid.toRows)
private def box12112_31_gram233_right : Option (Grid 12) := box12112_31_gram233_rightRows.map Grid.ofRows
private theorem box12112_31_gram233_right_eq : splitChild? row12112Orientation.signs box12112_31_gram233_run0 0 0 3 6 (-7054349415458) true = box12112_31_gram233_right := by decide +kernel

private def box12112_31_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram233_left.bind (run row12112Orientation.signs 32 0xb863b263b372b263b372b263b372b263b372b263b372b263b163b372b263b372b263b372b263b3729365b26395829271a051b376a1949172a052763271329286728575635163506286327632653261326032))).map Grid.toRows)
private def box12112_31_gram234_run0 : Option (Grid 12) := box12112_31_gram234_run0Rows.map Grid.ofRows
private theorem box12112_31_gram234_run0_eq : (box12112_31_gram233_left.bind (run row12112Orientation.signs 32 0xb863b263b372b263b372b263b372b263b372b263b372b263b163b372b263b372b263b372b263b3729365b26395829271a051b376a1949172a052763271329286728575635163506286327632653261326032)) = box12112_31_gram234_run0 := by decide +kernel

private def box12112_31_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram234_run0.bind (run row12112Orientation.signs 9 0xb863b263b372b263b372b263b372b263b372))).map Grid.toRows)
private def box12112_31_gram234_run32 : Option (Grid 12) := box12112_31_gram234_run32Rows.map Grid.ofRows
private theorem box12112_31_gram234_run32_eq : (box12112_31_gram234_run0.bind (run row12112Orientation.signs 9 0xb863b263b372b263b372b263b372b263b372)) = box12112_31_gram234_run32 := by decide +kernel

private theorem box12112_31_gram234_run : box12112_31_gram233_left.bind (run row12112Orientation.signs 41 0xb863b263b372b263b372b263b372b263b372b263b372b263b163b372b263b372b263b372b263b3729365b26395829271a051b376a1949172a052763271329286728575635163506286327632653261326032) = box12112_31_gram234_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb863b263b372b263b372b263b372b263b372b263b372b263b163b372b263b372b263b372b263b3729365b26395829271a051b376a1949172a052763271329286728575635163506286327632653261326032 box12112_31_gram234_run0_eq (box12112_31_gram234_run32_eq)

private def box12112_31_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram234_run32 0 0 2 8 (-159278395721532) false).map Grid.toRows)
private def box12112_31_gram234_left : Option (Grid 12) := box12112_31_gram234_leftRows.map Grid.ofRows
private theorem box12112_31_gram234_left_eq : splitChild? row12112Orientation.signs box12112_31_gram234_run32 0 0 2 8 (-159278395721532) false = box12112_31_gram234_left := by decide +kernel

private def box12112_31_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram234_run32 0 0 2 8 (-159278395721532) true).map Grid.toRows)
private def box12112_31_gram234_right : Option (Grid 12) := box12112_31_gram234_rightRows.map Grid.ofRows
private theorem box12112_31_gram234_right_eq : splitChild? row12112Orientation.signs box12112_31_gram234_run32 0 0 2 8 (-159278395721532) true = box12112_31_gram234_right := by decide +kernel

private def box12112_31_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram234_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3b563b372a3729172a732b13271329271a251a941a321a150a31051baa0b8a3b79286a8b5b1a5a2857285a1948673b5637563b2635163b063b872b372917276326532b1327132a051a721a150a0b89286a8b57285a194758372839183b863b563b2635163b06365825382b0825082b372863281328032))).map Grid.toRows)
private def box12112_31_gram235_run0 : Option (Grid 12) := box12112_31_gram235_run0Rows.map Grid.ofRows
private theorem box12112_31_gram235_run0_eq : (box12112_31_gram234_left.bind (run row12112Orientation.signs 32 0xb1a5a194b5a3b563b372a3729172a732b13271329271a251a941a321a150a31051baa0b8a3b79286a8b5b1a5a2857285a1948673b5637563b2635163b063b872b372917276326532b1327132a051a721a150a0b89286a8b57285a194758372839183b863b563b2635163b06365825382b0825082b372863281328032)) = box12112_31_gram235_run0 := by decide +kernel

private def box12112_31_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram235_run0.bind (run row12112Orientation.signs 30 0xb1a5a194b5a3b563b372a3729172a732b13271329271a251a941a321a150a31051baa0b8a3b79286a8b5b1a5a2857285a1948673b5637563b2635163))).map Grid.toRows)
private def box12112_31_gram235_run32 : Option (Grid 12) := box12112_31_gram235_run32Rows.map Grid.ofRows
private theorem box12112_31_gram235_run32_eq : (box12112_31_gram235_run0.bind (run row12112Orientation.signs 30 0xb1a5a194b5a3b563b372a3729172a732b13271329271a251a941a321a150a31051baa0b8a3b79286a8b5b1a5a2857285a1948673b5637563b2635163)) = box12112_31_gram235_run32 := by decide +kernel

private theorem box12112_31_gram235_run : box12112_31_gram234_left.bind (run row12112Orientation.signs 62 0xb1a5a194b5a3b563b372a3729172a732b13271329271a251a941a321a150a31051baa0b8a3b79286a8b5b1a5a2857285a1948673b5637563b2635163b063b872b372917276326532b1327132a051a721a150a0b89286a8b57285a194758372839183b863b563b2635163b06365825382b0825082b372863281328032) = box12112_31_gram235_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0xb1a5a194b5a3b563b372a3729172a732b13271329271a251a941a321a150a31051baa0b8a3b79286a8b5b1a5a2857285a1948673b5637563b2635163b063b872b372917276326532b1327132a051a721a150a0b89286a8b57285a194758372839183b863b563b2635163b06365825382b0825082b372863281328032 box12112_31_gram235_run0_eq (box12112_31_gram235_run32_eq)

def box12112_31_gram235 : Tree 12 := .close 62 0xb1a5a194b5a3b563b372a3729172a732b13271329271a251a941a321a150a31051baa0b8a3b79286a8b5b1a5a2857285a1948673b5637563b2635163b063b872b372917276326532b1327132a051a721a150a0b89286a8b57285a194758372839183b863b563b2635163b06365825382b0825082b372863281328032
private theorem box12112_31_gram235_checked : box12112_31_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram234_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram235_run (by decide +kernel)

private def box12112_31_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram234_right.bind (run row12112Orientation.signs 32 0xa0b8a8b5b563b263b063b872b372a051a150a0b8a8b5b563b263b063b872b372a051a194b2635163b372917265327132928672857563538250828652b0328032))).map Grid.toRows)
private def box12112_31_gram236_run0 : Option (Grid 12) := box12112_31_gram236_run0Rows.map Grid.ofRows
private theorem box12112_31_gram236_run0_eq : (box12112_31_gram234_right.bind (run row12112Orientation.signs 32 0xa0b8a8b5b563b263b063b872b372a051a150a0b8a8b5b563b263b063b872b372a051a194b2635163b372917265327132928672857563538250828652b0328032)) = box12112_31_gram236_run0 := by decide +kernel

private theorem box12112_31_gram236_run : box12112_31_gram234_right.bind (run row12112Orientation.signs 32 0xa0b8a8b5b563b263b063b872b372a051a150a0b8a8b5b563b263b063b872b372a051a194b2635163b372917265327132928672857563538250828652b0328032) = box12112_31_gram236_run0 :=
  box12112_31_gram236_run0_eq

private def box12112_31_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram236_run0 0 0 2 3 (33378856215019) false).map Grid.toRows)
private def box12112_31_gram236_left : Option (Grid 12) := box12112_31_gram236_leftRows.map Grid.ofRows
private theorem box12112_31_gram236_left_eq : splitChild? row12112Orientation.signs box12112_31_gram236_run0 0 0 2 3 (33378856215019) false = box12112_31_gram236_left := by decide +kernel

private def box12112_31_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram236_run0 0 0 2 3 (33378856215019) true).map Grid.toRows)
private def box12112_31_gram236_right : Option (Grid 12) := box12112_31_gram236_rightRows.map Grid.ofRows
private theorem box12112_31_gram236_right_eq : splitChild? row12112Orientation.signs box12112_31_gram236_run0 0 0 2 3 (33378856215019) true = box12112_31_gram236_right := by decide +kernel

private def box12112_31_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram236_left.bind (run row12112Orientation.signs 14 0x51baa1b8a8b5b1a5b563816351635382b37286326532b13261322130))).map Grid.toRows)
private def box12112_31_gram237_run0 : Option (Grid 12) := box12112_31_gram237_run0Rows.map Grid.ofRows
private theorem box12112_31_gram237_run0_eq : (box12112_31_gram236_left.bind (run row12112Orientation.signs 14 0x51baa1b8a8b5b1a5b563816351635382b37286326532b13261322130)) = box12112_31_gram237_run0 := by decide +kernel

private theorem box12112_31_gram237_run : box12112_31_gram236_left.bind (run row12112Orientation.signs 14 0x51baa1b8a8b5b1a5b563816351635382b37286326532b13261322130) = box12112_31_gram237_run0 :=
  box12112_31_gram237_run0_eq

def box12112_31_gram237 : Tree 12 := .close 14 0x51baa1b8a8b5b1a5b563816351635382b37286326532b13261322130
private theorem box12112_31_gram237_checked : box12112_31_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram236_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram237_run (by decide +kernel)

private def box12112_31_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram236_right.bind (run row12112Orientation.signs 14 0x51bab1a5a194b56351635382b37291726532b13261325132a1502130))).map Grid.toRows)
private def box12112_31_gram238_run0 : Option (Grid 12) := box12112_31_gram238_run0Rows.map Grid.ofRows
private theorem box12112_31_gram238_run0_eq : (box12112_31_gram236_right.bind (run row12112Orientation.signs 14 0x51bab1a5a194b56351635382b37291726532b13261325132a1502130)) = box12112_31_gram238_run0 := by decide +kernel

private theorem box12112_31_gram238_run : box12112_31_gram236_right.bind (run row12112Orientation.signs 14 0x51bab1a5a194b56351635382b37291726532b13261325132a1502130) = box12112_31_gram238_run0 :=
  box12112_31_gram238_run0_eq

def box12112_31_gram238 : Tree 12 := .close 14 0x51bab1a5a194b56351635382b37291726532b13261325132a1502130
private theorem box12112_31_gram238_checked : box12112_31_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram236_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram238_run (by decide +kernel)

def box12112_31_gram236 : Tree 12 := .split 32 0xa0b8a8b5b563b263b063b872b372a051a150a0b8a8b5b563b263b063b872b372a051a194b2635163b372917265327132928672857563538250828652b0328032 2 3 (33378856215019) box12112_31_gram237 box12112_31_gram238
private theorem box12112_31_gram236_checked : box12112_31_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram234_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram236_run box12112_31_gram236_left_eq box12112_31_gram236_right_eq box12112_31_gram237_checked box12112_31_gram238_checked

def box12112_31_gram234 : Tree 12 := .split 41 0xb863b263b372b263b372b263b372b263b372b263b372b263b163b372b263b372b263b372b263b3729365b26395829271a051b376a1949172a052763271329286728575635163506286327632653261326032 2 8 (-159278395721532) box12112_31_gram235 box12112_31_gram236
private theorem box12112_31_gram234_checked : box12112_31_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram233_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram234_run box12112_31_gram234_left_eq box12112_31_gram234_right_eq box12112_31_gram235_checked box12112_31_gram236_checked

private def box12112_31_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram233_right.bind (run row12112Orientation.signs 20 0xa8b5b863b563b263b372b263b163b372b263b372b263b37272857563b26350627632653261326032))).map Grid.toRows)
private def box12112_31_gram239_run0 : Option (Grid 12) := box12112_31_gram239_run0Rows.map Grid.ofRows
private theorem box12112_31_gram239_run0_eq : (box12112_31_gram233_right.bind (run row12112Orientation.signs 20 0xa8b5b863b563b263b372b263b163b372b263b372b263b37272857563b26350627632653261326032)) = box12112_31_gram239_run0 := by decide +kernel

private theorem box12112_31_gram239_run : box12112_31_gram233_right.bind (run row12112Orientation.signs 20 0xa8b5b863b563b263b372b263b163b372b263b372b263b37272857563b26350627632653261326032) = box12112_31_gram239_run0 :=
  box12112_31_gram239_run0_eq

private def box12112_31_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram239_run0 0 0 2 8 (-159278395721532) false).map Grid.toRows)
private def box12112_31_gram239_left : Option (Grid 12) := box12112_31_gram239_leftRows.map Grid.ofRows
private theorem box12112_31_gram239_left_eq : splitChild? row12112Orientation.signs box12112_31_gram239_run0 0 0 2 8 (-159278395721532) false = box12112_31_gram239_left := by decide +kernel

private def box12112_31_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram239_run0 0 0 2 8 (-159278395721532) true).map Grid.toRows)
private def box12112_31_gram239_right : Option (Grid 12) := box12112_31_gram239_rightRows.map Grid.ofRows
private theorem box12112_31_gram239_right_eq : splitChild? row12112Orientation.signs box12112_31_gram239_run0 0 0 2 8 (-159278395721532) true = box12112_31_gram239_right := by decide +kernel

private def box12112_31_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram239_left.bind (run row12112Orientation.signs 22 0x51baa1b8a8b5b1a5a194b5635163b872b37291726532b1329286728575837283b26381635382b37286528632))).map Grid.toRows)
private def box12112_31_gram240_run0 : Option (Grid 12) := box12112_31_gram240_run0Rows.map Grid.ofRows
private theorem box12112_31_gram240_run0_eq : (box12112_31_gram239_left.bind (run row12112Orientation.signs 22 0x51baa1b8a8b5b1a5a194b5635163b872b37291726532b1329286728575837283b26381635382b37286528632)) = box12112_31_gram240_run0 := by decide +kernel

private theorem box12112_31_gram240_run : box12112_31_gram239_left.bind (run row12112Orientation.signs 22 0x51baa1b8a8b5b1a5a194b5635163b872b37291726532b1329286728575837283b26381635382b37286528632) = box12112_31_gram240_run0 :=
  box12112_31_gram240_run0_eq

def box12112_31_gram240 : Tree 12 := .close 22 0x51baa1b8a8b5b1a5a194b5635163b872b37291726532b1329286728575837283b26381635382b37286528632
private theorem box12112_31_gram240_checked : box12112_31_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram239_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram240_run (by decide +kernel)

private def box12112_31_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram239_right.bind (run row12112Orientation.signs 22 0xa0b8a8b5b563b063b872b372b032a051b263b372a194b263b372917292867285a08551635382508286528032))).map Grid.toRows)
private def box12112_31_gram241_run0 : Option (Grid 12) := box12112_31_gram241_run0Rows.map Grid.ofRows
private theorem box12112_31_gram241_run0_eq : (box12112_31_gram239_right.bind (run row12112Orientation.signs 22 0xa0b8a8b5b563b063b872b372b032a051b263b372a194b263b372917292867285a08551635382508286528032)) = box12112_31_gram241_run0 := by decide +kernel

private theorem box12112_31_gram241_run : box12112_31_gram239_right.bind (run row12112Orientation.signs 22 0xa0b8a8b5b563b063b872b372b032a051b263b372a194b263b372917292867285a08551635382508286528032) = box12112_31_gram241_run0 :=
  box12112_31_gram241_run0_eq

private def box12112_31_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram241_run0 0 0 2 3 (33378856215019) false).map Grid.toRows)
private def box12112_31_gram241_left : Option (Grid 12) := box12112_31_gram241_leftRows.map Grid.ofRows
private theorem box12112_31_gram241_left_eq : splitChild? row12112Orientation.signs box12112_31_gram241_run0 0 0 2 3 (33378856215019) false = box12112_31_gram241_left := by decide +kernel

private def box12112_31_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram241_run0 0 0 2 3 (33378856215019) true).map Grid.toRows)
private def box12112_31_gram241_right : Option (Grid 12) := box12112_31_gram241_rightRows.map Grid.ofRows
private theorem box12112_31_gram241_right_eq : splitChild? row12112Orientation.signs box12112_31_gram241_run0 0 0 2 3 (33378856215019) true = box12112_31_gram241_right := by decide +kernel

private def box12112_31_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram241_left.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5b563816351635382b37286326532b1326132a1502130))).map Grid.toRows)
private def box12112_31_gram242_run0 : Option (Grid 12) := box12112_31_gram242_run0Rows.map Grid.ofRows
private theorem box12112_31_gram242_run0_eq : (box12112_31_gram241_left.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5b563816351635382b37286326532b1326132a1502130)) = box12112_31_gram242_run0 := by decide +kernel

private theorem box12112_31_gram242_run : box12112_31_gram241_left.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5b563816351635382b37286326532b1326132a1502130) = box12112_31_gram242_run0 :=
  box12112_31_gram242_run0_eq

def box12112_31_gram242 : Tree 12 := .close 15 0x51baa1b8a8b5b1a5b563816351635382b37286326532b1326132a1502130
private theorem box12112_31_gram242_checked : box12112_31_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram241_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram242_run (by decide +kernel)

private def box12112_31_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram241_right.bind (run row12112Orientation.signs 8 0x51bab1a5a1949172b1325132a1502130))).map Grid.toRows)
private def box12112_31_gram243_run0 : Option (Grid 12) := box12112_31_gram243_run0Rows.map Grid.ofRows
private theorem box12112_31_gram243_run0_eq : (box12112_31_gram241_right.bind (run row12112Orientation.signs 8 0x51bab1a5a1949172b1325132a1502130)) = box12112_31_gram243_run0 := by decide +kernel

private theorem box12112_31_gram243_run : box12112_31_gram241_right.bind (run row12112Orientation.signs 8 0x51bab1a5a1949172b1325132a1502130) = box12112_31_gram243_run0 :=
  box12112_31_gram243_run0_eq

def box12112_31_gram243 : Tree 12 := .close 8 0x51bab1a5a1949172b1325132a1502130
private theorem box12112_31_gram243_checked : box12112_31_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram241_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram243_run (by decide +kernel)

def box12112_31_gram241 : Tree 12 := .split 22 0xa0b8a8b5b563b063b872b372b032a051b263b372a194b263b372917292867285a08551635382508286528032 2 3 (33378856215019) box12112_31_gram242 box12112_31_gram243
private theorem box12112_31_gram241_checked : box12112_31_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram239_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram241_run box12112_31_gram241_left_eq box12112_31_gram241_right_eq box12112_31_gram242_checked box12112_31_gram243_checked

def box12112_31_gram239 : Tree 12 := .split 20 0xa8b5b863b563b263b372b263b163b372b263b372b263b37272857563b26350627632653261326032 2 8 (-159278395721532) box12112_31_gram240 box12112_31_gram241
private theorem box12112_31_gram239_checked : box12112_31_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram233_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram239_run box12112_31_gram239_left_eq box12112_31_gram239_right_eq box12112_31_gram240_checked box12112_31_gram241_checked

def box12112_31_gram233 : Tree 12 := .split 4 0x7283865265322130 3 6 (-7054349415458) box12112_31_gram234 box12112_31_gram239
private theorem box12112_31_gram233_checked : box12112_31_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram232_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram233_run box12112_31_gram233_left_eq box12112_31_gram233_right_eq box12112_31_gram234_checked box12112_31_gram239_checked

private def box12112_31_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram232_right.bind (run row12112Orientation.signs 32 0x703171baa1b7b1a4a1647183a653a372b172a172b43264916481428170814361a251a721a3218490648043104210b38781967285a194918371838673b263b372a172936290627632753284914081a37192719071a251a941a721b870a3b7b38781969286728591837183b8738673b263b063b082b372a172936276327532653271327032849170819271a251a7215120b387819692867285a1947583728391838673b863b2635382b3729362b16281528632763281327132613251328032603292712130))).map Grid.toRows)
private def box12112_31_gram244_run0 : Option (Grid 12) := box12112_31_gram244_run0Rows.map Grid.ofRows
private theorem box12112_31_gram244_run0_eq : (box12112_31_gram232_right.bind (run row12112Orientation.signs 32 0x703171baa1b7b1a4a1647183a653a372b172a172b43264916481428170814361a251a721a3218490648043104210b38781967285a194918371838673b263b372a172936290627632753284914081a37192719071a251a941a721b870a3b7b38781969286728591837183b8738673b263b063b082b372a172936276327532653271327032849170819271a251a7215120b387819692867285a1947583728391838673b863b2635382b3729362b16281528632763281327132613251328032603292712130)) = box12112_31_gram244_run0 := by decide +kernel

private def box12112_31_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram244_run0.bind (run row12112Orientation.signs 32 0x703171baa1b7b1a4a1647183a653a372b172a172b43264916481428170814361a251a721a3218490648043104210b38781967285a194918371838673b263b372a172936290627632753284914081a37192719071a251a941a721b870a3b7b38781969286728591837183b8738673b263b063b082b372a172936276327532653271327032))).map Grid.toRows)
private def box12112_31_gram244_run32 : Option (Grid 12) := box12112_31_gram244_run32Rows.map Grid.ofRows
private theorem box12112_31_gram244_run32_eq : (box12112_31_gram244_run0.bind (run row12112Orientation.signs 32 0x703171baa1b7b1a4a1647183a653a372b172a172b43264916481428170814361a251a721a3218490648043104210b38781967285a194918371838673b263b372a172936290627632753284914081a37192719071a251a941a721b870a3b7b38781969286728591837183b8738673b263b063b082b372a172936276327532653271327032)) = box12112_31_gram244_run32 := by decide +kernel

private def box12112_31_gram244_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram244_run32.bind (run row12112Orientation.signs 32 0x703171baa1b7b1a4a1647183a653a372b172a172b43264916481428170814361a251a721a3218490648043104210b38781967285a194918371838673b263b372a1729362))).map Grid.toRows)
private def box12112_31_gram244_run64 : Option (Grid 12) := box12112_31_gram244_run64Rows.map Grid.ofRows
private theorem box12112_31_gram244_run64_eq : (box12112_31_gram244_run32.bind (run row12112Orientation.signs 32 0x703171baa1b7b1a4a1647183a653a372b172a172b43264916481428170814361a251a721a3218490648043104210b38781967285a194918371838673b263b372a1729362)) = box12112_31_gram244_run64 := by decide +kernel

private def box12112_31_gram244_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram244_run64.bind (run row12112Orientation.signs 2 0x703171ba))).map Grid.toRows)
private def box12112_31_gram244_run96 : Option (Grid 12) := box12112_31_gram244_run96Rows.map Grid.ofRows
private theorem box12112_31_gram244_run96_eq : (box12112_31_gram244_run64.bind (run row12112Orientation.signs 2 0x703171ba)) = box12112_31_gram244_run96 := by decide +kernel

private theorem box12112_31_gram244_run : box12112_31_gram232_right.bind (run row12112Orientation.signs 98 0x703171baa1b7b1a4a1647183a653a372b172a172b43264916481428170814361a251a721a3218490648043104210b38781967285a194918371838673b263b372a172936290627632753284914081a37192719071a251a941a721b870a3b7b38781969286728591837183b8738673b263b063b082b372a172936276327532653271327032849170819271a251a7215120b387819692867285a1947583728391838673b863b2635382b3729362b16281528632763281327132613251328032603292712130) = box12112_31_gram244_run96 :=
  run_from_eq row12112Orientation.signs 32 66 0x703171baa1b7b1a4a1647183a653a372b172a172b43264916481428170814361a251a721a3218490648043104210b38781967285a194918371838673b263b372a172936290627632753284914081a37192719071a251a941a721b870a3b7b38781969286728591837183b8738673b263b063b082b372a172936276327532653271327032849170819271a251a7215120b387819692867285a1947583728391838673b863b2635382b3729362b16281528632763281327132613251328032603292712130 box12112_31_gram244_run0_eq (run_from_eq row12112Orientation.signs 32 34 0x703171baa1b7b1a4a1647183a653a372b172a172b43264916481428170814361a251a721a3218490648043104210b38781967285a194918371838673b263b372a172936290627632753284914081a37192719071a251a941a721b870a3b7b38781969286728591837183b8738673b263b063b082b372a172936276327532653271327032 box12112_31_gram244_run32_eq (run_from_eq row12112Orientation.signs 32 2 0x703171baa1b7b1a4a1647183a653a372b172a172b43264916481428170814361a251a721a3218490648043104210b38781967285a194918371838673b263b372a1729362 box12112_31_gram244_run64_eq (box12112_31_gram244_run96_eq)))

def box12112_31_gram244 : Tree 12 := .close 98 0x703171baa1b7b1a4a1647183a653a372b172a172b43264916481428170814361a251a721a3218490648043104210b38781967285a194918371838673b263b372a172936290627632753284914081a37192719071a251a941a721b870a3b7b38781969286728591837183b8738673b263b063b082b372a172936276327532653271327032849170819271a251a7215120b387819692867285a1947583728391838673b863b2635382b3729362b16281528632763281327132613251328032603292712130
private theorem box12112_31_gram244_checked : box12112_31_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram232_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram244_run (by decide +kernel)

def box12112_31_gram232 : Tree 12 := .split 19 0x9172b387928672858673b863b26375327132b3877285b8637532b387a2857283b86350828632 2 3 (36331608302049) box12112_31_gram233 box12112_31_gram244
private theorem box12112_31_gram232_checked : box12112_31_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram231_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram232_run box12112_31_gram232_left_eq box12112_31_gram232_right_eq box12112_31_gram233_checked box12112_31_gram244_checked

private def box12112_31_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram231_right.bind (run row12112Orientation.signs 5 0x72857532728350828652))).map Grid.toRows)
private def box12112_31_gram245_run0 : Option (Grid 12) := box12112_31_gram245_run0Rows.map Grid.ofRows
private theorem box12112_31_gram245_run0_eq : (box12112_31_gram231_right.bind (run row12112Orientation.signs 5 0x72857532728350828652)) = box12112_31_gram245_run0 := by decide +kernel

private theorem box12112_31_gram245_run : box12112_31_gram231_right.bind (run row12112Orientation.signs 5 0x72857532728350828652) = box12112_31_gram245_run0 :=
  box12112_31_gram245_run0_eq

private def box12112_31_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram245_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram245_left : Option (Grid 12) := box12112_31_gram245_leftRows.map Grid.ofRows
private theorem box12112_31_gram245_left_eq : splitChild? row12112Orientation.signs box12112_31_gram245_run0 0 0 2 3 (36331608302049) false = box12112_31_gram245_left := by decide +kernel

private def box12112_31_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram245_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram245_right : Option (Grid 12) := box12112_31_gram245_rightRows.map Grid.ofRows
private theorem box12112_31_gram245_right_eq : splitChild? row12112Orientation.signs box12112_31_gram245_run0 0 0 2 3 (36331608302049) true = box12112_31_gram245_right := by decide +kernel

private def box12112_31_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram245_left.bind (run row12112Orientation.signs 16 0xb372a3b6b263b372b263b372b26371324210b376b16576837283538286322130))).map Grid.toRows)
private def box12112_31_gram246_run0 : Option (Grid 12) := box12112_31_gram246_run0Rows.map Grid.ofRows
private theorem box12112_31_gram246_run0_eq : (box12112_31_gram245_left.bind (run row12112Orientation.signs 16 0xb372a3b6b263b372b263b372b26371324210b376b16576837283538286322130)) = box12112_31_gram246_run0 := by decide +kernel

private theorem box12112_31_gram246_run : box12112_31_gram245_left.bind (run row12112Orientation.signs 16 0xb372a3b6b263b372b263b372b26371324210b376b16576837283538286322130) = box12112_31_gram246_run0 :=
  box12112_31_gram246_run0_eq

private def box12112_31_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram246_run0 0 0 3 6 (-7054349415458) false).map Grid.toRows)
private def box12112_31_gram246_left : Option (Grid 12) := box12112_31_gram246_leftRows.map Grid.ofRows
private theorem box12112_31_gram246_left_eq : splitChild? row12112Orientation.signs box12112_31_gram246_run0 0 0 3 6 (-7054349415458) false = box12112_31_gram246_left := by decide +kernel

private def box12112_31_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram246_run0 0 0 3 6 (-7054349415458) true).map Grid.toRows)
private def box12112_31_gram246_right : Option (Grid 12) := box12112_31_gram246_rightRows.map Grid.ofRows
private theorem box12112_31_gram246_right_eq : splitChild? row12112Orientation.signs box12112_31_gram246_run0 0 0 3 6 (-7054349415458) true = box12112_31_gram246_right := by decide +kernel

private def box12112_31_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram246_left.bind (run row12112Orientation.signs 24 0x6194917474b2b4327432743164314231431043b24251405154ba9172b432425154ba9286b563b2635163863265326132))).map Grid.toRows)
private def box12112_31_gram247_run0 : Option (Grid 12) := box12112_31_gram247_run0Rows.map Grid.ofRows
private theorem box12112_31_gram247_run0_eq : (box12112_31_gram246_left.bind (run row12112Orientation.signs 24 0x6194917474b2b4327432743164314231431043b24251405154ba9172b432425154ba9286b563b2635163863265326132)) = box12112_31_gram247_run0 := by decide +kernel

private theorem box12112_31_gram247_run : box12112_31_gram246_left.bind (run row12112Orientation.signs 24 0x6194917474b2b4327432743164314231431043b24251405154ba9172b432425154ba9286b563b2635163863265326132) = box12112_31_gram247_run0 :=
  box12112_31_gram247_run0_eq

def box12112_31_gram247 : Tree 12 := .close 24 0x6194917474b2b4327432743164314231431043b24251405154ba9172b432425154ba9286b563b2635163863265326132
private theorem box12112_31_gram247_checked : box12112_31_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram246_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram247_run (by decide +kernel)

private def box12112_31_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram246_right.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a4a152b832b432b1324251431054bab263a253b4324251405154baa3b5b5638163516365326132))).map Grid.toRows)
private def box12112_31_gram248_run0 : Option (Grid 12) := box12112_31_gram248_run0Rows.map Grid.ofRows
private theorem box12112_31_gram248_run0_eq : (box12112_31_gram246_right.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a4a152b832b432b1324251431054bab263a253b4324251405154baa3b5b5638163516365326132)) = box12112_31_gram248_run0 := by decide +kernel

private theorem box12112_31_gram248_run : box12112_31_gram246_right.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a4a152b832b432b1324251431054bab263a253b4324251405154baa3b5b5638163516365326132) = box12112_31_gram248_run0 :=
  box12112_31_gram248_run0_eq

def box12112_31_gram248 : Tree 12 := .close 23 0x51baa1b8a8b5b1a4a152b832b432b1324251431054bab263a253b4324251405154baa3b5b5638163516365326132
private theorem box12112_31_gram248_checked : box12112_31_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram246_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram248_run (by decide +kernel)

def box12112_31_gram246 : Tree 12 := .split 16 0xb372a3b6b263b372b263b372b26371324210b376b16576837283538286322130 3 6 (-7054349415458) box12112_31_gram247 box12112_31_gram248
private theorem box12112_31_gram246_checked : box12112_31_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram245_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram246_run box12112_31_gram246_left_eq box12112_31_gram246_right_eq box12112_31_gram247_checked box12112_31_gram248_checked

private def box12112_31_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram245_right.bind (run row12112Orientation.signs 9 0x713272838652863265328132513280322130))).map Grid.toRows)
private def box12112_31_gram249_run0 : Option (Grid 12) := box12112_31_gram249_run0Rows.map Grid.ofRows
private theorem box12112_31_gram249_run0_eq : (box12112_31_gram245_right.bind (run row12112Orientation.signs 9 0x713272838652863265328132513280322130)) = box12112_31_gram249_run0 := by decide +kernel

private theorem box12112_31_gram249_run : box12112_31_gram245_right.bind (run row12112Orientation.signs 9 0x713272838652863265328132513280322130) = box12112_31_gram249_run0 :=
  box12112_31_gram249_run0_eq

private def box12112_31_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram249_run0 0 0 3 6 (-7054349415458) false).map Grid.toRows)
private def box12112_31_gram249_left : Option (Grid 12) := box12112_31_gram249_leftRows.map Grid.ofRows
private theorem box12112_31_gram249_left_eq : splitChild? row12112Orientation.signs box12112_31_gram249_run0 0 0 3 6 (-7054349415458) false = box12112_31_gram249_left := by decide +kernel

private def box12112_31_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram249_run0 0 0 3 6 (-7054349415458) true).map Grid.toRows)
private def box12112_31_gram249_right : Option (Grid 12) := box12112_31_gram249_rightRows.map Grid.ofRows
private theorem box12112_31_gram249_right_eq : splitChild? row12112Orientation.signs box12112_31_gram249_run0 0 0 3 6 (-7054349415458) true = box12112_31_gram249_right := by decide +kernel

private def box12112_31_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram249_left.bind (run row12112Orientation.signs 32 0xb863b263b372b263b372a0b7b263b063b372b263b372b263b372b263b372b263b163b37293629271a051a721a1949183b263b372936292719183b263936292719286b3767063506286327632653261326032))).map Grid.toRows)
private def box12112_31_gram250_run0 : Option (Grid 12) := box12112_31_gram250_run0Rows.map Grid.ofRows
private theorem box12112_31_gram250_run0_eq : (box12112_31_gram249_left.bind (run row12112Orientation.signs 32 0xb863b263b372b263b372a0b7b263b063b372b263b372b263b372b263b372b263b163b37293629271a051a721a1949183b263b372936292719183b263936292719286b3767063506286327632653261326032)) = box12112_31_gram250_run0 := by decide +kernel

private def box12112_31_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram250_run0.bind (run row12112Orientation.signs 9 0xb863b263b372b263b372a0b7b263b063b372))).map Grid.toRows)
private def box12112_31_gram250_run32 : Option (Grid 12) := box12112_31_gram250_run32Rows.map Grid.ofRows
private theorem box12112_31_gram250_run32_eq : (box12112_31_gram250_run0.bind (run row12112Orientation.signs 9 0xb863b263b372b263b372a0b7b263b063b372)) = box12112_31_gram250_run32 := by decide +kernel

private theorem box12112_31_gram250_run : box12112_31_gram249_left.bind (run row12112Orientation.signs 41 0xb863b263b372b263b372a0b7b263b063b372b263b372b263b372b263b372b263b163b37293629271a051a721a1949183b263b372936292719183b263936292719286b3767063506286327632653261326032) = box12112_31_gram250_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb863b263b372b263b372a0b7b263b063b372b263b372b263b372b263b372b263b163b37293629271a051a721a1949183b263b372936292719183b263936292719286b3767063506286327632653261326032 box12112_31_gram250_run0_eq (box12112_31_gram250_run32_eq)

private def box12112_31_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram250_run32 0 0 2 8 (-148073848626442) false).map Grid.toRows)
private def box12112_31_gram250_left : Option (Grid 12) := box12112_31_gram250_leftRows.map Grid.ofRows
private theorem box12112_31_gram250_left_eq : splitChild? row12112Orientation.signs box12112_31_gram250_run32 0 0 2 8 (-148073848626442) false = box12112_31_gram250_left := by decide +kernel

private def box12112_31_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram250_run32 0 0 2 8 (-148073848626442) true).map Grid.toRows)
private def box12112_31_gram250_right : Option (Grid 12) := box12112_31_gram250_rightRows.map Grid.ofRows
private theorem box12112_31_gram250_right_eq : splitChild? row12112Orientation.signs box12112_31_gram250_run32 0 0 2 8 (-148073848626442) true = box12112_31_gram250_right := by decide +kernel

private def box12112_31_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram250_left.bind (run row12112Orientation.signs 26 0x51bab1a5a194b563b372a941a150512051baa0b8a8b5b1a5a19472839183b863b5635163b06353825082b3728632b13281328032))).map Grid.toRows)
private def box12112_31_gram251_run0 : Option (Grid 12) := box12112_31_gram251_run0Rows.map Grid.ofRows
private theorem box12112_31_gram251_run0_eq : (box12112_31_gram250_left.bind (run row12112Orientation.signs 26 0x51bab1a5a194b563b372a941a150512051baa0b8a8b5b1a5a19472839183b863b5635163b06353825082b3728632b13281328032)) = box12112_31_gram251_run0 := by decide +kernel

private theorem box12112_31_gram251_run : box12112_31_gram250_left.bind (run row12112Orientation.signs 26 0x51bab1a5a194b563b372a941a150512051baa0b8a8b5b1a5a19472839183b863b5635163b06353825082b3728632b13281328032) = box12112_31_gram251_run0 :=
  box12112_31_gram251_run0_eq

def box12112_31_gram251 : Tree 12 := .close 26 0x51bab1a5a194b563b372a941a150512051baa0b8a8b5b1a5a19472839183b863b5635163b06353825082b3728632b13281328032
private theorem box12112_31_gram251_checked : box12112_31_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram250_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram251_run (by decide +kernel)

private def box12112_31_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram250_right.bind (run row12112Orientation.signs 30 0x91a4a1b2b1729172a1527132a2b1a251a941a15051baa0b89286a8b5b1a5a19472839183b5635163b0635063658253825082b87280628632b1328132))).map Grid.toRows)
private def box12112_31_gram252_run0 : Option (Grid 12) := box12112_31_gram252_run0Rows.map Grid.ofRows
private theorem box12112_31_gram252_run0_eq : (box12112_31_gram250_right.bind (run row12112Orientation.signs 30 0x91a4a1b2b1729172a1527132a2b1a251a941a15051baa0b89286a8b5b1a5a19472839183b5635163b0635063658253825082b87280628632b1328132)) = box12112_31_gram252_run0 := by decide +kernel

private theorem box12112_31_gram252_run : box12112_31_gram250_right.bind (run row12112Orientation.signs 30 0x91a4a1b2b1729172a1527132a2b1a251a941a15051baa0b89286a8b5b1a5a19472839183b5635163b0635063658253825082b87280628632b1328132) = box12112_31_gram252_run0 :=
  box12112_31_gram252_run0_eq

def box12112_31_gram252 : Tree 12 := .close 30 0x91a4a1b2b1729172a1527132a2b1a251a941a15051baa0b89286a8b5b1a5a19472839183b5635163b0635063658253825082b87280628632b1328132
private theorem box12112_31_gram252_checked : box12112_31_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram250_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram252_run (by decide +kernel)

def box12112_31_gram250 : Tree 12 := .split 41 0xb863b263b372b263b372a0b7b263b063b372b263b372b263b372b263b372b263b163b37293629271a051a721a1949183b263b372936292719183b263936292719286b3767063506286327632653261326032 2 8 (-148073848626442) box12112_31_gram251 box12112_31_gram252
private theorem box12112_31_gram250_checked : box12112_31_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram249_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram250_run box12112_31_gram250_left_eq box12112_31_gram250_right_eq box12112_31_gram251_checked box12112_31_gram252_checked

private def box12112_31_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram249_right.bind (run row12112Orientation.signs 32 0xa0b8a8b5b863b563b263b372b032a051b263b372b263b372a0b7b263b063b372a721a1949183b263b163b372b263b372936292719183b263b372b2637063936292719286b376506286527632653261326032))).map Grid.toRows)
private def box12112_31_gram253_run0 : Option (Grid 12) := box12112_31_gram253_run0Rows.map Grid.ofRows
private theorem box12112_31_gram253_run0_eq : (box12112_31_gram249_right.bind (run row12112Orientation.signs 32 0xa0b8a8b5b863b563b263b372b032a051b263b372b263b372a0b7b263b063b372a721a1949183b263b163b372b263b372936292719183b263b372b2637063936292719286b376506286527632653261326032)) = box12112_31_gram253_run0 := by decide +kernel

private def box12112_31_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram253_run0.bind (run row12112Orientation.signs 9 0xa0b8a8b5b863b563b263b372b032a051b263))).map Grid.toRows)
private def box12112_31_gram253_run32 : Option (Grid 12) := box12112_31_gram253_run32Rows.map Grid.ofRows
private theorem box12112_31_gram253_run32_eq : (box12112_31_gram253_run0.bind (run row12112Orientation.signs 9 0xa0b8a8b5b863b563b263b372b032a051b263)) = box12112_31_gram253_run32 := by decide +kernel

private theorem box12112_31_gram253_run : box12112_31_gram249_right.bind (run row12112Orientation.signs 41 0xa0b8a8b5b863b563b263b372b032a051b263b372b263b372a0b7b263b063b372a721a1949183b263b163b372b263b372936292719183b263b372b2637063936292719286b376506286527632653261326032) = box12112_31_gram253_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xa0b8a8b5b863b563b263b372b032a051b263b372b263b372a0b7b263b063b372a721a1949183b263b163b372b263b372936292719183b263b372b2637063936292719286b376506286527632653261326032 box12112_31_gram253_run0_eq (box12112_31_gram253_run32_eq)

private def box12112_31_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram253_run32 0 0 2 8 (-148073848626442) false).map Grid.toRows)
private def box12112_31_gram253_left : Option (Grid 12) := box12112_31_gram253_leftRows.map Grid.ofRows
private theorem box12112_31_gram253_left_eq : splitChild? row12112Orientation.signs box12112_31_gram253_run32 0 0 2 8 (-148073848626442) false = box12112_31_gram253_left := by decide +kernel

private def box12112_31_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram253_run32 0 0 2 8 (-148073848626442) true).map Grid.toRows)
private def box12112_31_gram253_right : Option (Grid 12) := box12112_31_gram253_rightRows.map Grid.ofRows
private theorem box12112_31_gram253_right_eq : splitChild? row12112Orientation.signs box12112_31_gram253_run32 0 0 2 8 (-148073848626442) true = box12112_31_gram253_right := by decide +kernel

private def box12112_31_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram253_left.bind (run row12112Orientation.signs 24 0xb1a2a1525132a2b1a251a150512051baa0b8a8b5b1a5a1949183b863b5635163538250828632b1328132b0328032a150))).map Grid.toRows)
private def box12112_31_gram254_run0 : Option (Grid 12) := box12112_31_gram254_run0Rows.map Grid.ofRows
private theorem box12112_31_gram254_run0_eq : (box12112_31_gram253_left.bind (run row12112Orientation.signs 24 0xb1a2a1525132a2b1a251a150512051baa0b8a8b5b1a5a1949183b863b5635163538250828632b1328132b0328032a150)) = box12112_31_gram254_run0 := by decide +kernel

private theorem box12112_31_gram254_run : box12112_31_gram253_left.bind (run row12112Orientation.signs 24 0xb1a2a1525132a2b1a251a150512051baa0b8a8b5b1a5a1949183b863b5635163538250828632b1328132b0328032a150) = box12112_31_gram254_run0 :=
  box12112_31_gram254_run0_eq

def box12112_31_gram254 : Tree 12 := .close 24 0xb1a2a1525132a2b1a251a150512051baa0b8a8b5b1a5a1949183b863b5635163538250828632b1328132b0328032a150
private theorem box12112_31_gram254_checked : box12112_31_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram253_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram254_run (by decide +kernel)

private def box12112_31_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram253_right.bind (run row12112Orientation.signs 24 0xb1a2b172a1527132a2b1a251a15051baa0b8a8b5b1a5a19472839183b5635163506365825382508280628632b1328132))).map Grid.toRows)
private def box12112_31_gram255_run0 : Option (Grid 12) := box12112_31_gram255_run0Rows.map Grid.ofRows
private theorem box12112_31_gram255_run0_eq : (box12112_31_gram253_right.bind (run row12112Orientation.signs 24 0xb1a2b172a1527132a2b1a251a15051baa0b8a8b5b1a5a19472839183b5635163506365825382508280628632b1328132)) = box12112_31_gram255_run0 := by decide +kernel

private theorem box12112_31_gram255_run : box12112_31_gram253_right.bind (run row12112Orientation.signs 24 0xb1a2b172a1527132a2b1a251a15051baa0b8a8b5b1a5a19472839183b5635163506365825382508280628632b1328132) = box12112_31_gram255_run0 :=
  box12112_31_gram255_run0_eq

def box12112_31_gram255 : Tree 12 := .close 24 0xb1a2b172a1527132a2b1a251a15051baa0b8a8b5b1a5a19472839183b5635163506365825382508280628632b1328132
private theorem box12112_31_gram255_checked : box12112_31_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram253_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram255_run (by decide +kernel)

def box12112_31_gram253 : Tree 12 := .split 41 0xa0b8a8b5b863b563b263b372b032a051b263b372b263b372a0b7b263b063b372a721a1949183b263b163b372b263b372936292719183b263b372b2637063936292719286b376506286527632653261326032 2 8 (-148073848626442) box12112_31_gram254 box12112_31_gram255
private theorem box12112_31_gram253_checked : box12112_31_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram249_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram253_run box12112_31_gram253_left_eq box12112_31_gram253_right_eq box12112_31_gram254_checked box12112_31_gram255_checked

def box12112_31_gram249 : Tree 12 := .split 9 0x713272838652863265328132513280322130 3 6 (-7054349415458) box12112_31_gram250 box12112_31_gram253
private theorem box12112_31_gram249_checked : box12112_31_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram245_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram249_run box12112_31_gram249_left_eq box12112_31_gram249_right_eq box12112_31_gram250_checked box12112_31_gram253_checked

def box12112_31_gram245 : Tree 12 := .split 5 0x72857532728350828652 2 3 (36331608302049) box12112_31_gram246 box12112_31_gram249
private theorem box12112_31_gram245_checked : box12112_31_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram231_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram245_run box12112_31_gram245_left_eq box12112_31_gram245_right_eq box12112_31_gram246_checked box12112_31_gram249_checked

def box12112_31_gram231 : Tree 12 := .split 1 0x6532 2 8 (-153676122173987) box12112_31_gram232 box12112_31_gram245
theorem box12112_31_gram231_checked : box12112_31_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram201_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram231_run box12112_31_gram231_left_eq box12112_31_gram231_right_eq box12112_31_gram232_checked box12112_31_gram245_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
