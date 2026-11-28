module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.Bounds

/-! # Gram checks for row 12112 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_1_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram248_left.bind (run row12112Orientation.signs 2 0x86527280))).map Grid.toRows)
private def box12112_1_gram249_run0 : Option (Grid 12) := box12112_1_gram249_run0Rows.map Grid.ofRows
private theorem box12112_1_gram249_run0_eq : (box12112_1_gram248_left.bind (run row12112Orientation.signs 2 0x86527280)) = box12112_1_gram249_run0 := by decide +kernel

private theorem box12112_1_gram249_run : box12112_1_gram248_left.bind (run row12112Orientation.signs 2 0x86527280) = box12112_1_gram249_run0 :=
  box12112_1_gram249_run0_eq

private def box12112_1_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram249_run0 0 0 2 3 (45718393557831) false).map Grid.toRows)
private def box12112_1_gram249_left : Option (Grid 12) := box12112_1_gram249_leftRows.map Grid.ofRows
private theorem box12112_1_gram249_left_eq : splitChild? row12112Orientation.signs box12112_1_gram249_run0 0 0 2 3 (45718393557831) false = box12112_1_gram249_left := by decide +kernel

private def box12112_1_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram249_run0 0 0 2 3 (45718393557831) true).map Grid.toRows)
private def box12112_1_gram249_right : Option (Grid 12) := box12112_1_gram249_rightRows.map Grid.ofRows
private theorem box12112_1_gram249_right_eq : splitChild? row12112Orientation.signs box12112_1_gram249_run0 0 0 2 3 (45718393557831) true = box12112_1_gram249_right := by decide +kernel

private def box12112_1_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram249_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_1_gram250_run0 : Option (Grid 12) := box12112_1_gram250_run0Rows.map Grid.ofRows
private theorem box12112_1_gram250_run0_eq : (box12112_1_gram249_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_1_gram250_run0 := by decide +kernel

private theorem box12112_1_gram250_run : box12112_1_gram249_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_1_gram250_run0 :=
  box12112_1_gram250_run0_eq

private def box12112_1_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram250_run0 0 0 3 6 (34148023756720) false).map Grid.toRows)
private def box12112_1_gram250_left : Option (Grid 12) := box12112_1_gram250_leftRows.map Grid.ofRows
private theorem box12112_1_gram250_left_eq : splitChild? row12112Orientation.signs box12112_1_gram250_run0 0 0 3 6 (34148023756720) false = box12112_1_gram250_left := by decide +kernel

private def box12112_1_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram250_run0 0 0 3 6 (34148023756720) true).map Grid.toRows)
private def box12112_1_gram250_right : Option (Grid 12) := box12112_1_gram250_rightRows.map Grid.ofRows
private theorem box12112_1_gram250_right_eq : splitChild? row12112Orientation.signs box12112_1_gram250_run0 0 0 3 6 (34148023756720) true = box12112_1_gram250_right := by decide +kernel

private def box12112_1_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram250_left.bind (run row12112Orientation.signs 6 0x516386535162653261326032))).map Grid.toRows)
private def box12112_1_gram251_run0 : Option (Grid 12) := box12112_1_gram251_run0Rows.map Grid.ofRows
private theorem box12112_1_gram251_run0_eq : (box12112_1_gram250_left.bind (run row12112Orientation.signs 6 0x516386535162653261326032)) = box12112_1_gram251_run0 := by decide +kernel

private theorem box12112_1_gram251_run : box12112_1_gram250_left.bind (run row12112Orientation.signs 6 0x516386535162653261326032) = box12112_1_gram251_run0 :=
  box12112_1_gram251_run0_eq

private def box12112_1_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram251_run0 0 0 2 8 (-180405787128448) false).map Grid.toRows)
private def box12112_1_gram251_left : Option (Grid 12) := box12112_1_gram251_leftRows.map Grid.ofRows
private theorem box12112_1_gram251_left_eq : splitChild? row12112Orientation.signs box12112_1_gram251_run0 0 0 2 8 (-180405787128448) false = box12112_1_gram251_left := by decide +kernel

private def box12112_1_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram251_run0 0 0 2 8 (-180405787128448) true).map Grid.toRows)
private def box12112_1_gram251_right : Option (Grid 12) := box12112_1_gram251_rightRows.map Grid.ofRows
private theorem box12112_1_gram251_right_eq : splitChild? row12112Orientation.signs box12112_1_gram251_run0 0 0 2 8 (-180405787128448) true = box12112_1_gram251_right := by decide +kernel

private def box12112_1_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram251_left.bind (run row12112Orientation.signs 32 0xa231a321a1502150a31051baa0b8b0a8a2b7a285b1a4a3b2b372a172b832b432b1327132a051a7214280a850a150213043104210a0b8a3b7a0b7a8b5a7b5a28572857085a875a1949183b873b563b2635163b06350636082b372a0514051a7217580328054ba5386a2857285a8759365a1949183b563b2635163a7b2b372a1729362806286328132713261325132703260327580213095865386a2857285a875936592657283b26350638653a7b26082b3727532653270323280958653867285b1657283b5637563b26386535382b37280628632653260323280b38776837283b08250828062b8328632))).map Grid.toRows)
private def box12112_1_gram252_run0 : Option (Grid 12) := box12112_1_gram252_run0Rows.map Grid.ofRows
private theorem box12112_1_gram252_run0_eq : (box12112_1_gram251_left.bind (run row12112Orientation.signs 32 0xa231a321a1502150a31051baa0b8b0a8a2b7a285b1a4a3b2b372a172b832b432b1327132a051a7214280a850a150213043104210a0b8a3b7a0b7a8b5a7b5a28572857085a875a1949183b873b563b2635163b06350636082b372a0514051a7217580328054ba5386a2857285a8759365a1949183b563b2635163a7b2b372a1729362806286328132713261325132703260327580213095865386a2857285a875936592657283b26350638653a7b26082b3727532653270323280958653867285b1657283b5637563b26386535382b37280628632653260323280b38776837283b08250828062b8328632)) = box12112_1_gram252_run0 := by decide +kernel

private def box12112_1_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram252_run0.bind (run row12112Orientation.signs 32 0xa231a321a1502150a31051baa0b8b0a8a2b7a285b1a4a3b2b372a172b832b432b1327132a051a7214280a850a150213043104210a0b8a3b7a0b7a8b5a7b5a28572857085a875a1949183b873b563b2635163b06350636082b372a0514051a7217580328054ba5386a2857285a8759365a1949183b563b2635163a7b2b372a1729362806286328132713261325132703260327580213095865386a2857285a875936592657283b2635063))).map Grid.toRows)
private def box12112_1_gram252_run32 : Option (Grid 12) := box12112_1_gram252_run32Rows.map Grid.ofRows
private theorem box12112_1_gram252_run32_eq : (box12112_1_gram252_run0.bind (run row12112Orientation.signs 32 0xa231a321a1502150a31051baa0b8b0a8a2b7a285b1a4a3b2b372a172b832b432b1327132a051a7214280a850a150213043104210a0b8a3b7a0b7a8b5a7b5a28572857085a875a1949183b873b563b2635163b06350636082b372a0514051a7217580328054ba5386a2857285a8759365a1949183b563b2635163a7b2b372a1729362806286328132713261325132703260327580213095865386a2857285a875936592657283b2635063)) = box12112_1_gram252_run32 := by decide +kernel

private def box12112_1_gram252_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram252_run32.bind (run row12112Orientation.signs 32 0xa231a321a1502150a31051baa0b8b0a8a2b7a285b1a4a3b2b372a172b832b432b1327132a051a7214280a850a150213043104210a0b8a3b7a0b7a8b5a7b5a28572857085a875a1949183b873b563b2635163b06350636082b372a0514051a7217580328054ba5386a285))).map Grid.toRows)
private def box12112_1_gram252_run64 : Option (Grid 12) := box12112_1_gram252_run64Rows.map Grid.ofRows
private theorem box12112_1_gram252_run64_eq : (box12112_1_gram252_run32.bind (run row12112Orientation.signs 32 0xa231a321a1502150a31051baa0b8b0a8a2b7a285b1a4a3b2b372a172b832b432b1327132a051a7214280a850a150213043104210a0b8a3b7a0b7a8b5a7b5a28572857085a875a1949183b873b563b2635163b06350636082b372a0514051a7217580328054ba5386a285)) = box12112_1_gram252_run64 := by decide +kernel

private def box12112_1_gram252_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram252_run64.bind (run row12112Orientation.signs 21 0xa231a321a1502150a31051baa0b8b0a8a2b7a285b1a4a3b2b372a172b832b432b1327132a051a7214280))).map Grid.toRows)
private def box12112_1_gram252_run96 : Option (Grid 12) := box12112_1_gram252_run96Rows.map Grid.ofRows
private theorem box12112_1_gram252_run96_eq : (box12112_1_gram252_run64.bind (run row12112Orientation.signs 21 0xa231a321a1502150a31051baa0b8b0a8a2b7a285b1a4a3b2b372a172b832b432b1327132a051a7214280)) = box12112_1_gram252_run96 := by decide +kernel

private theorem box12112_1_gram252_run : box12112_1_gram251_left.bind (run row12112Orientation.signs 117 0xa231a321a1502150a31051baa0b8b0a8a2b7a285b1a4a3b2b372a172b832b432b1327132a051a7214280a850a150213043104210a0b8a3b7a0b7a8b5a7b5a28572857085a875a1949183b873b563b2635163b06350636082b372a0514051a7217580328054ba5386a2857285a8759365a1949183b563b2635163a7b2b372a1729362806286328132713261325132703260327580213095865386a2857285a875936592657283b26350638653a7b26082b3727532653270323280958653867285b1657283b5637563b26386535382b37280628632653260323280b38776837283b08250828062b8328632) = box12112_1_gram252_run96 :=
  run_from_eq row12112Orientation.signs 32 85 0xa231a321a1502150a31051baa0b8b0a8a2b7a285b1a4a3b2b372a172b832b432b1327132a051a7214280a850a150213043104210a0b8a3b7a0b7a8b5a7b5a28572857085a875a1949183b873b563b2635163b06350636082b372a0514051a7217580328054ba5386a2857285a8759365a1949183b563b2635163a7b2b372a1729362806286328132713261325132703260327580213095865386a2857285a875936592657283b26350638653a7b26082b3727532653270323280958653867285b1657283b5637563b26386535382b37280628632653260323280b38776837283b08250828062b8328632 box12112_1_gram252_run0_eq (run_from_eq row12112Orientation.signs 32 53 0xa231a321a1502150a31051baa0b8b0a8a2b7a285b1a4a3b2b372a172b832b432b1327132a051a7214280a850a150213043104210a0b8a3b7a0b7a8b5a7b5a28572857085a875a1949183b873b563b2635163b06350636082b372a0514051a7217580328054ba5386a2857285a8759365a1949183b563b2635163a7b2b372a1729362806286328132713261325132703260327580213095865386a2857285a875936592657283b2635063 box12112_1_gram252_run32_eq (run_from_eq row12112Orientation.signs 32 21 0xa231a321a1502150a31051baa0b8b0a8a2b7a285b1a4a3b2b372a172b832b432b1327132a051a7214280a850a150213043104210a0b8a3b7a0b7a8b5a7b5a28572857085a875a1949183b873b563b2635163b06350636082b372a0514051a7217580328054ba5386a285 box12112_1_gram252_run64_eq (box12112_1_gram252_run96_eq)))

def box12112_1_gram252 : Tree 12 := .close 117 0xa231a321a1502150a31051baa0b8b0a8a2b7a285b1a4a3b2b372a172b832b432b1327132a051a7214280a850a150213043104210a0b8a3b7a0b7a8b5a7b5a28572857085a875a1949183b873b563b2635163b06350636082b372a0514051a7217580328054ba5386a2857285a8759365a1949183b563b2635163a7b2b372a1729362806286328132713261325132703260327580213095865386a2857285a875936592657283b26350638653a7b26082b3727532653270323280958653867285b1657283b5637563b26386535382b37280628632653260323280b38776837283b08250828062b8328632
private theorem box12112_1_gram252_checked : box12112_1_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram251_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram252_run (by decide +kernel)

private def box12112_1_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram251_right.bind (run row12112Orientation.signs 3 0x728575637683))).map Grid.toRows)
private def box12112_1_gram253_run0 : Option (Grid 12) := box12112_1_gram253_run0Rows.map Grid.ofRows
private theorem box12112_1_gram253_run0_eq : (box12112_1_gram251_right.bind (run row12112Orientation.signs 3 0x728575637683)) = box12112_1_gram253_run0 := by decide +kernel

private theorem box12112_1_gram253_run : box12112_1_gram251_right.bind (run row12112Orientation.signs 3 0x728575637683) = box12112_1_gram253_run0 :=
  box12112_1_gram253_run0_eq

private def box12112_1_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram253_run0 0 0 2 3 (29931728633646) false).map Grid.toRows)
private def box12112_1_gram253_left : Option (Grid 12) := box12112_1_gram253_leftRows.map Grid.ofRows
private theorem box12112_1_gram253_left_eq : splitChild? row12112Orientation.signs box12112_1_gram253_run0 0 0 2 3 (29931728633646) false = box12112_1_gram253_left := by decide +kernel

private def box12112_1_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram253_run0 0 0 2 3 (29931728633646) true).map Grid.toRows)
private def box12112_1_gram253_right : Option (Grid 12) := box12112_1_gram253_rightRows.map Grid.ofRows
private theorem box12112_1_gram253_right_eq : splitChild? row12112Orientation.signs box12112_1_gram253_run0 0 0 2 3 (29931728633646) true = box12112_1_gram253_right := by decide +kernel

private def box12112_1_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram253_left.bind (run row12112Orientation.signs 32 0xb1a4a154b45343b2b3724251431054bab432b13242514031431054ba7285b563b26343b2b37275324031b26343b2b372425154bab563b263b372b263b163b3727285b263b3727532728575324210728572837563b26351636532613251322130))).map Grid.toRows)
private def box12112_1_gram254_run0 : Option (Grid 12) := box12112_1_gram254_run0Rows.map Grid.ofRows
private theorem box12112_1_gram254_run0_eq : (box12112_1_gram253_left.bind (run row12112Orientation.signs 32 0xb1a4a154b45343b2b3724251431054bab432b13242514031431054ba7285b563b26343b2b37275324031b26343b2b372425154bab563b263b372b263b163b3727285b263b3727532728575324210728572837563b26351636532613251322130)) = box12112_1_gram254_run0 := by decide +kernel

private def box12112_1_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram254_run0.bind (run row12112Orientation.signs 16 0xb1a4a154b45343b2b3724251431054bab432b13242514031431054ba7285b563))).map Grid.toRows)
private def box12112_1_gram254_run32 : Option (Grid 12) := box12112_1_gram254_run32Rows.map Grid.ofRows
private theorem box12112_1_gram254_run32_eq : (box12112_1_gram254_run0.bind (run row12112Orientation.signs 16 0xb1a4a154b45343b2b3724251431054bab432b13242514031431054ba7285b563)) = box12112_1_gram254_run32 := by decide +kernel

private theorem box12112_1_gram254_run : box12112_1_gram253_left.bind (run row12112Orientation.signs 48 0xb1a4a154b45343b2b3724251431054bab432b13242514031431054ba7285b563b26343b2b37275324031b26343b2b372425154bab563b263b372b263b163b3727285b263b3727532728575324210728572837563b26351636532613251322130) = box12112_1_gram254_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb1a4a154b45343b2b3724251431054bab432b13242514031431054ba7285b563b26343b2b37275324031b26343b2b372425154bab563b263b372b263b163b3727285b263b3727532728575324210728572837563b26351636532613251322130 box12112_1_gram254_run0_eq (box12112_1_gram254_run32_eq)

def box12112_1_gram254 : Tree 12 := .close 48 0xb1a4a154b45343b2b3724251431054bab432b13242514031431054ba7285b563b26343b2b37275324031b26343b2b372425154bab563b263b372b263b163b3727285b263b3727532728575324210728572837563b26351636532613251322130
private theorem box12112_1_gram254_checked : box12112_1_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram253_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram254_run (by decide +kernel)

private def box12112_1_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram253_right.bind (run row12112Orientation.signs 32 0xa532a2b1a251a3215321a15051baa0b8a3b7a8b5b1a5b873b563b263b063b372b172a172b1327132a251a721b321b1a57285b563b263b372a17275327132a2517285a05280527532503275217285a194728391837563b26350639362b1627632813261325132603292712130))).map Grid.toRows)
private def box12112_1_gram255_run0 : Option (Grid 12) := box12112_1_gram255_run0Rows.map Grid.ofRows
private theorem box12112_1_gram255_run0_eq : (box12112_1_gram253_right.bind (run row12112Orientation.signs 32 0xa532a2b1a251a3215321a15051baa0b8a3b7a8b5b1a5b873b563b263b063b372b172a172b1327132a251a721b321b1a57285b563b263b372a17275327132a2517285a05280527532503275217285a194728391837563b26350639362b1627632813261325132603292712130)) = box12112_1_gram255_run0 := by decide +kernel

private def box12112_1_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram255_run0.bind (run row12112Orientation.signs 22 0xa532a2b1a251a3215321a15051baa0b8a3b7a8b5b1a5b873b563b263b063b372b172a172b1327132a251a721))).map Grid.toRows)
private def box12112_1_gram255_run32 : Option (Grid 12) := box12112_1_gram255_run32Rows.map Grid.ofRows
private theorem box12112_1_gram255_run32_eq : (box12112_1_gram255_run0.bind (run row12112Orientation.signs 22 0xa532a2b1a251a3215321a15051baa0b8a3b7a8b5b1a5b873b563b263b063b372b172a172b1327132a251a721)) = box12112_1_gram255_run32 := by decide +kernel

private theorem box12112_1_gram255_run : box12112_1_gram253_right.bind (run row12112Orientation.signs 54 0xa532a2b1a251a3215321a15051baa0b8a3b7a8b5b1a5b873b563b263b063b372b172a172b1327132a251a721b321b1a57285b563b263b372a17275327132a2517285a05280527532503275217285a194728391837563b26350639362b1627632813261325132603292712130) = box12112_1_gram255_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xa532a2b1a251a3215321a15051baa0b8a3b7a8b5b1a5b873b563b263b063b372b172a172b1327132a251a721b321b1a57285b563b263b372a17275327132a2517285a05280527532503275217285a194728391837563b26350639362b1627632813261325132603292712130 box12112_1_gram255_run0_eq (box12112_1_gram255_run32_eq)

def box12112_1_gram255 : Tree 12 := .close 54 0xa532a2b1a251a3215321a15051baa0b8a3b7a8b5b1a5b873b563b263b063b372b172a172b1327132a251a721b321b1a57285b563b263b372a17275327132a2517285a05280527532503275217285a194728391837563b26350639362b1627632813261325132603292712130
private theorem box12112_1_gram255_checked : box12112_1_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram253_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram255_run (by decide +kernel)

def box12112_1_gram253 : Tree 12 := .split 3 0x728575637683 2 3 (29931728633646) box12112_1_gram254 box12112_1_gram255
private theorem box12112_1_gram253_checked : box12112_1_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram251_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram253_run box12112_1_gram253_left_eq box12112_1_gram253_right_eq box12112_1_gram254_checked box12112_1_gram255_checked

def box12112_1_gram251 : Tree 12 := .split 6 0x516386535162653261326032 2 8 (-180405787128448) box12112_1_gram252 box12112_1_gram253
private theorem box12112_1_gram251_checked : box12112_1_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram250_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram251_run box12112_1_gram251_left_eq box12112_1_gram251_right_eq box12112_1_gram252_checked box12112_1_gram253_checked

private def box12112_1_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram250_right.bind (run row12112Orientation.signs 5 0x75637683516265326132))).map Grid.toRows)
private def box12112_1_gram256_run0 : Option (Grid 12) := box12112_1_gram256_run0Rows.map Grid.ofRows
private theorem box12112_1_gram256_run0_eq : (box12112_1_gram250_right.bind (run row12112Orientation.signs 5 0x75637683516265326132)) = box12112_1_gram256_run0 := by decide +kernel

private theorem box12112_1_gram256_run : box12112_1_gram250_right.bind (run row12112Orientation.signs 5 0x75637683516265326132) = box12112_1_gram256_run0 :=
  box12112_1_gram256_run0_eq

private def box12112_1_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram256_run0 0 0 2 8 (-180405787128448) false).map Grid.toRows)
private def box12112_1_gram256_left : Option (Grid 12) := box12112_1_gram256_leftRows.map Grid.ofRows
private theorem box12112_1_gram256_left_eq : splitChild? row12112Orientation.signs box12112_1_gram256_run0 0 0 2 8 (-180405787128448) false = box12112_1_gram256_left := by decide +kernel

private def box12112_1_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram256_run0 0 0 2 8 (-180405787128448) true).map Grid.toRows)
private def box12112_1_gram256_right : Option (Grid 12) := box12112_1_gram256_rightRows.map Grid.ofRows
private theorem box12112_1_gram256_right_eq : splitChild? row12112Orientation.signs box12112_1_gram256_run0 0 0 2 8 (-180405787128448) true = box12112_1_gram256_right := by decide +kernel

private def box12112_1_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram256_left.bind (run row12112Orientation.signs 32 0xa8b5a2857285b5637563b26376b2b372b832a8b57285b5637563b26376b2b372b832728572837563b26376b2b3726532328054ba53867285b5637563b26376b2b37280627285b2638653b3727532653253867285b1657283b26351638653b372863265326032758032807285b5637563b2635063b3728062863265326132703260323280b387768372835082b83286328032))).map Grid.toRows)
private def box12112_1_gram257_run0 : Option (Grid 12) := box12112_1_gram257_run0Rows.map Grid.ofRows
private theorem box12112_1_gram257_run0_eq : (box12112_1_gram256_left.bind (run row12112Orientation.signs 32 0xa8b5a2857285b5637563b26376b2b372b832a8b57285b5637563b26376b2b372b832728572837563b26376b2b3726532328054ba53867285b5637563b26376b2b37280627285b2638653b3727532653253867285b1657283b26351638653b372863265326032758032807285b5637563b2635063b3728062863265326132703260323280b387768372835082b83286328032)) = box12112_1_gram257_run0 := by decide +kernel

private def box12112_1_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram257_run0.bind (run row12112Orientation.signs 32 0xa8b5a2857285b5637563b26376b2b372b832a8b57285b5637563b26376b2b372b832728572837563b26376b2b3726532328054ba53867285b5637563b26376b2b37280627285b2638653b372753265325386))).map Grid.toRows)
private def box12112_1_gram257_run32 : Option (Grid 12) := box12112_1_gram257_run32Rows.map Grid.ofRows
private theorem box12112_1_gram257_run32_eq : (box12112_1_gram257_run0.bind (run row12112Orientation.signs 32 0xa8b5a2857285b5637563b26376b2b372b832a8b57285b5637563b26376b2b372b832728572837563b26376b2b3726532328054ba53867285b5637563b26376b2b37280627285b2638653b372753265325386)) = box12112_1_gram257_run32 := by decide +kernel

private def box12112_1_gram257_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram257_run32.bind (run row12112Orientation.signs 9 0xa8b5a2857285b5637563b26376b2b372b832))).map Grid.toRows)
private def box12112_1_gram257_run64 : Option (Grid 12) := box12112_1_gram257_run64Rows.map Grid.ofRows
private theorem box12112_1_gram257_run64_eq : (box12112_1_gram257_run32.bind (run row12112Orientation.signs 9 0xa8b5a2857285b5637563b26376b2b372b832)) = box12112_1_gram257_run64 := by decide +kernel

private theorem box12112_1_gram257_run : box12112_1_gram256_left.bind (run row12112Orientation.signs 73 0xa8b5a2857285b5637563b26376b2b372b832a8b57285b5637563b26376b2b372b832728572837563b26376b2b3726532328054ba53867285b5637563b26376b2b37280627285b2638653b3727532653253867285b1657283b26351638653b372863265326032758032807285b5637563b2635063b3728062863265326132703260323280b387768372835082b83286328032) = box12112_1_gram257_run64 :=
  run_from_eq row12112Orientation.signs 32 41 0xa8b5a2857285b5637563b26376b2b372b832a8b57285b5637563b26376b2b372b832728572837563b26376b2b3726532328054ba53867285b5637563b26376b2b37280627285b2638653b3727532653253867285b1657283b26351638653b372863265326032758032807285b5637563b2635063b3728062863265326132703260323280b387768372835082b83286328032 box12112_1_gram257_run0_eq (run_from_eq row12112Orientation.signs 32 9 0xa8b5a2857285b5637563b26376b2b372b832a8b57285b5637563b26376b2b372b832728572837563b26376b2b3726532328054ba53867285b5637563b26376b2b37280627285b2638653b372753265325386 box12112_1_gram257_run32_eq (box12112_1_gram257_run64_eq))

private def box12112_1_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram257_run64 0 0 2 3 (26521430475673) false).map Grid.toRows)
private def box12112_1_gram257_left : Option (Grid 12) := box12112_1_gram257_leftRows.map Grid.ofRows
private theorem box12112_1_gram257_left_eq : splitChild? row12112Orientation.signs box12112_1_gram257_run64 0 0 2 3 (26521430475673) false = box12112_1_gram257_left := by decide +kernel

private def box12112_1_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram257_run64 0 0 2 3 (26521430475673) true).map Grid.toRows)
private def box12112_1_gram257_right : Option (Grid 12) := box12112_1_gram257_rightRows.map Grid.ofRows
private theorem box12112_1_gram257_right_eq : splitChild? row12112Orientation.signs box12112_1_gram257_run64 0 0 2 3 (26521430475673) true = box12112_1_gram257_right := by decide +kernel

private def box12112_1_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram257_left.bind (run row12112Orientation.signs 32 0xb1a4a1949183a953a3b2b3729362b432b132a1328132a341431095865386a3b593659265b563b263865343b2b372a1726532713242514051a72151204210a3b795865386a7b5a28572857283b5637563b263865376b25382b372a172b3628632653271325132a7212130))).map Grid.toRows)
private def box12112_1_gram258_run0 : Option (Grid 12) := box12112_1_gram258_run0Rows.map Grid.ofRows
private theorem box12112_1_gram258_run0_eq : (box12112_1_gram257_left.bind (run row12112Orientation.signs 32 0xb1a4a1949183a953a3b2b3729362b432b132a1328132a341431095865386a3b593659265b563b263865343b2b372a1726532713242514051a72151204210a3b795865386a7b5a28572857283b5637563b263865376b25382b372a172b3628632653271325132a7212130)) = box12112_1_gram258_run0 := by decide +kernel

private def box12112_1_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram258_run0.bind (run row12112Orientation.signs 21 0xb1a4a1949183a953a3b2b3729362b432b132a1328132a341431095865386a3b593659265b563b2638653))).map Grid.toRows)
private def box12112_1_gram258_run32 : Option (Grid 12) := box12112_1_gram258_run32Rows.map Grid.ofRows
private theorem box12112_1_gram258_run32_eq : (box12112_1_gram258_run0.bind (run row12112Orientation.signs 21 0xb1a4a1949183a953a3b2b3729362b432b132a1328132a341431095865386a3b593659265b563b2638653)) = box12112_1_gram258_run32 := by decide +kernel

private theorem box12112_1_gram258_run : box12112_1_gram257_left.bind (run row12112Orientation.signs 53 0xb1a4a1949183a953a3b2b3729362b432b132a1328132a341431095865386a3b593659265b563b263865343b2b372a1726532713242514051a72151204210a3b795865386a7b5a28572857283b5637563b263865376b25382b372a172b3628632653271325132a7212130) = box12112_1_gram258_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0xb1a4a1949183a953a3b2b3729362b432b132a1328132a341431095865386a3b593659265b563b263865343b2b372a1726532713242514051a72151204210a3b795865386a7b5a28572857283b5637563b263865376b25382b372a172b3628632653271325132a7212130 box12112_1_gram258_run0_eq (box12112_1_gram258_run32_eq)

def box12112_1_gram258 : Tree 12 := .close 53 0xb1a4a1949183a953a3b2b3729362b432b132a1328132a341431095865386a3b593659265b563b263865343b2b372a1726532713242514051a72151204210a3b795865386a7b5a28572857283b5637563b263865376b25382b372a172b3628632653271325132a7212130
private theorem box12112_1_gram258_checked : box12112_1_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram257_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram258_run (by decide +kernel)

private def box12112_1_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram257_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_1_gram259_run0 : Option (Grid 12) := box12112_1_gram259_run0Rows.map Grid.ofRows
private theorem box12112_1_gram259_run0_eq : (box12112_1_gram257_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_1_gram259_run0 := by decide +kernel

private theorem box12112_1_gram259_run : box12112_1_gram257_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_1_gram259_run0 :=
  box12112_1_gram259_run0_eq

def box12112_1_gram259 : Tree 12 := .close 1 0x8032
private theorem box12112_1_gram259_checked : box12112_1_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram257_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram259_run (by decide +kernel)

def box12112_1_gram257 : Tree 12 := .split 73 0xa8b5a2857285b5637563b26376b2b372b832a8b57285b5637563b26376b2b372b832728572837563b26376b2b3726532328054ba53867285b5637563b26376b2b37280627285b2638653b3727532653253867285b1657283b26351638653b372863265326032758032807285b5637563b2635063b3728062863265326132703260323280b387768372835082b83286328032 2 3 (26521430475673) box12112_1_gram258 box12112_1_gram259
private theorem box12112_1_gram257_checked : box12112_1_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram256_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram257_run box12112_1_gram257_left_eq box12112_1_gram257_right_eq box12112_1_gram258_checked box12112_1_gram259_checked

private def box12112_1_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram256_right.bind (run row12112Orientation.signs 21 0xb263b3727285b263b37275327285b263b37275327285b263b37275327285b263b37275327285b173b263))).map Grid.toRows)
private def box12112_1_gram260_run0 : Option (Grid 12) := box12112_1_gram260_run0Rows.map Grid.ofRows
private theorem box12112_1_gram260_run0_eq : (box12112_1_gram256_right.bind (run row12112Orientation.signs 21 0xb263b3727285b263b37275327285b263b37275327285b263b37275327285b263b37275327285b173b263)) = box12112_1_gram260_run0 := by decide +kernel

private theorem box12112_1_gram260_run : box12112_1_gram256_right.bind (run row12112Orientation.signs 21 0xb263b3727285b263b37275327285b263b37275327285b263b37275327285b263b37275327285b173b263) = box12112_1_gram260_run0 :=
  box12112_1_gram260_run0_eq

private def box12112_1_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram260_run0 0 0 2 3 (29931728633646) false).map Grid.toRows)
private def box12112_1_gram260_left : Option (Grid 12) := box12112_1_gram260_leftRows.map Grid.ofRows
private theorem box12112_1_gram260_left_eq : splitChild? row12112Orientation.signs box12112_1_gram260_run0 0 0 2 3 (29931728633646) false = box12112_1_gram260_left := by decide +kernel

private def box12112_1_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram260_run0 0 0 2 3 (29931728633646) true).map Grid.toRows)
private def box12112_1_gram260_right : Option (Grid 12) := box12112_1_gram260_rightRows.map Grid.ofRows
private theorem box12112_1_gram260_right_eq : splitChild? row12112Orientation.signs box12112_1_gram260_run0 0 0 2 3 (29931728633646) true = box12112_1_gram260_right := by decide +kernel

private def box12112_1_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram260_left.bind (run row12112Orientation.signs 32 0xa2b8a8b5a285b87376b2b372b532a8b57285b8737563b26376b2b372b362b53272857563b26376b2b372a3b672859265b263a6b29582b372b362a052753272859265b263b372753242107285a3657283b2635063b3727532653260322130))).map Grid.toRows)
private def box12112_1_gram261_run0 : Option (Grid 12) := box12112_1_gram261_run0Rows.map Grid.ofRows
private theorem box12112_1_gram261_run0_eq : (box12112_1_gram260_left.bind (run row12112Orientation.signs 32 0xa2b8a8b5a285b87376b2b372b532a8b57285b8737563b26376b2b372b362b53272857563b26376b2b372a3b672859265b263a6b29582b372b362a052753272859265b263b372753242107285a3657283b2635063b3727532653260322130)) = box12112_1_gram261_run0 := by decide +kernel

private def box12112_1_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram261_run0.bind (run row12112Orientation.signs 15 0xa2b8a8b5a285b87376b2b372b532a8b57285b8737563b26376b2b372b362))).map Grid.toRows)
private def box12112_1_gram261_run32 : Option (Grid 12) := box12112_1_gram261_run32Rows.map Grid.ofRows
private theorem box12112_1_gram261_run32_eq : (box12112_1_gram261_run0.bind (run row12112Orientation.signs 15 0xa2b8a8b5a285b87376b2b372b532a8b57285b8737563b26376b2b372b362)) = box12112_1_gram261_run32 := by decide +kernel

private theorem box12112_1_gram261_run : box12112_1_gram260_left.bind (run row12112Orientation.signs 47 0xa2b8a8b5a285b87376b2b372b532a8b57285b8737563b26376b2b372b362b53272857563b26376b2b372a3b672859265b263a6b29582b372b362a052753272859265b263b372753242107285a3657283b2635063b3727532653260322130) = box12112_1_gram261_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xa2b8a8b5a285b87376b2b372b532a8b57285b8737563b26376b2b372b362b53272857563b26376b2b372a3b672859265b263a6b29582b372b362a052753272859265b263b372753242107285a3657283b2635063b3727532653260322130 box12112_1_gram261_run0_eq (box12112_1_gram261_run32_eq)

private def box12112_1_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram261_run32 0 0 3 6 (46291544848772) false).map Grid.toRows)
private def box12112_1_gram261_left : Option (Grid 12) := box12112_1_gram261_leftRows.map Grid.ofRows
private theorem box12112_1_gram261_left_eq : splitChild? row12112Orientation.signs box12112_1_gram261_run32 0 0 3 6 (46291544848772) false = box12112_1_gram261_left := by decide +kernel

private def box12112_1_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram261_run32 0 0 3 6 (46291544848772) true).map Grid.toRows)
private def box12112_1_gram261_right : Option (Grid 12) := box12112_1_gram261_rightRows.map Grid.ofRows
private theorem box12112_1_gram261_right_eq : splitChild? row12112Orientation.signs box12112_1_gram261_run32 0 0 3 6 (46291544848772) true = box12112_1_gram261_right := by decide +kernel

private def box12112_1_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram261_left.bind (run row12112Orientation.signs 28 0x21baa2b8b1a5a285a86586b3b873b263a6b2b132a132a341a3b243b2b372a152425154baa2b8a8b5b8a57285b5637563b263516365326132))).map Grid.toRows)
private def box12112_1_gram262_run0 : Option (Grid 12) := box12112_1_gram262_run0Rows.map Grid.ofRows
private theorem box12112_1_gram262_run0_eq : (box12112_1_gram261_left.bind (run row12112Orientation.signs 28 0x21baa2b8b1a5a285a86586b3b873b263a6b2b132a132a341a3b243b2b372a152425154baa2b8a8b5b8a57285b5637563b263516365326132)) = box12112_1_gram262_run0 := by decide +kernel

private theorem box12112_1_gram262_run : box12112_1_gram261_left.bind (run row12112Orientation.signs 28 0x21baa2b8b1a5a285a86586b3b873b263a6b2b132a132a341a3b243b2b372a152425154baa2b8a8b5b8a57285b5637563b263516365326132) = box12112_1_gram262_run0 :=
  box12112_1_gram262_run0_eq

def box12112_1_gram262 : Tree 12 := .close 28 0x21baa2b8b1a5a285a86586b3b873b263a6b2b132a132a341a3b243b2b372a152425154baa2b8a8b5b8a57285b5637563b263516365326132
private theorem box12112_1_gram262_checked : box12112_1_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram261_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram262_run (by decide +kernel)

private def box12112_1_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram261_right.bind (run row12112Orientation.signs 32 0x21a5a194a9b3b983b873b3729172b362a352a13271325132a231a120a3b8a2b8a0b893b692b6a8b5b8a5a28572859265a8b382b372b380b3b983b873b5637563b2635163b063a3b2b3629362b06265326032))).map Grid.toRows)
private def box12112_1_gram263_run0 : Option (Grid 12) := box12112_1_gram263_run0Rows.map Grid.ofRows
private theorem box12112_1_gram263_run0_eq : (box12112_1_gram261_right.bind (run row12112Orientation.signs 32 0x21a5a194a9b3b983b873b3729172b362a352a13271325132a231a120a3b8a2b8a0b893b692b6a8b5b8a5a28572859265a8b382b372b380b3b983b873b5637563b2635163b063a3b2b3629362b06265326032)) = box12112_1_gram263_run0 := by decide +kernel

private def box12112_1_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram263_run0.bind (run row12112Orientation.signs 9 0x21a5a194a9b3b983b873b3729172b362a352))).map Grid.toRows)
private def box12112_1_gram263_run32 : Option (Grid 12) := box12112_1_gram263_run32Rows.map Grid.ofRows
private theorem box12112_1_gram263_run32_eq : (box12112_1_gram263_run0.bind (run row12112Orientation.signs 9 0x21a5a194a9b3b983b873b3729172b362a352)) = box12112_1_gram263_run32 := by decide +kernel

private theorem box12112_1_gram263_run : box12112_1_gram261_right.bind (run row12112Orientation.signs 41 0x21a5a194a9b3b983b873b3729172b362a352a13271325132a231a120a3b8a2b8a0b893b692b6a8b5b8a5a28572859265a8b382b372b380b3b983b873b5637563b2635163b063a3b2b3629362b06265326032) = box12112_1_gram263_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x21a5a194a9b3b983b873b3729172b362a352a13271325132a231a120a3b8a2b8a0b893b692b6a8b5b8a5a28572859265a8b382b372b380b3b983b873b5637563b2635163b063a3b2b3629362b06265326032 box12112_1_gram263_run0_eq (box12112_1_gram263_run32_eq)

def box12112_1_gram263 : Tree 12 := .close 41 0x21a5a194a9b3b983b873b3729172b362a352a13271325132a231a120a3b8a2b8a0b893b692b6a8b5b8a5a28572859265a8b382b372b380b3b983b873b5637563b2635163b063a3b2b3629362b06265326032
private theorem box12112_1_gram263_checked : box12112_1_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram261_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram263_run (by decide +kernel)

def box12112_1_gram261 : Tree 12 := .split 47 0xa2b8a8b5a285b87376b2b372b532a8b57285b8737563b26376b2b372b362b53272857563b26376b2b372a3b672859265b263a6b29582b372b362a052753272859265b263b372753242107285a3657283b2635063b3727532653260322130 3 6 (46291544848772) box12112_1_gram262 box12112_1_gram263
private theorem box12112_1_gram261_checked : box12112_1_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram260_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram261_run box12112_1_gram261_left_eq box12112_1_gram261_right_eq box12112_1_gram262_checked box12112_1_gram263_checked

private def box12112_1_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram260_right.bind (run row12112Orientation.signs 26 0x51bab1a5a194b563b3729172a1527132a2b1b1a5a2857285a19472839183b563b263b372936275326532b1328132513292712130))).map Grid.toRows)
private def box12112_1_gram264_run0 : Option (Grid 12) := box12112_1_gram264_run0Rows.map Grid.ofRows
private theorem box12112_1_gram264_run0_eq : (box12112_1_gram260_right.bind (run row12112Orientation.signs 26 0x51bab1a5a194b563b3729172a1527132a2b1b1a5a2857285a19472839183b563b263b372936275326532b1328132513292712130)) = box12112_1_gram264_run0 := by decide +kernel

private theorem box12112_1_gram264_run : box12112_1_gram260_right.bind (run row12112Orientation.signs 26 0x51bab1a5a194b563b3729172a1527132a2b1b1a5a2857285a19472839183b563b263b372936275326532b1328132513292712130) = box12112_1_gram264_run0 :=
  box12112_1_gram264_run0_eq

def box12112_1_gram264 : Tree 12 := .close 26 0x51bab1a5a194b563b3729172a1527132a2b1b1a5a2857285a19472839183b563b263b372936275326532b1328132513292712130
private theorem box12112_1_gram264_checked : box12112_1_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram260_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram264_run (by decide +kernel)

def box12112_1_gram260 : Tree 12 := .split 21 0xb263b3727285b263b37275327285b263b37275327285b263b37275327285b263b37275327285b173b263 2 3 (29931728633646) box12112_1_gram261 box12112_1_gram264
private theorem box12112_1_gram260_checked : box12112_1_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram256_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram260_run box12112_1_gram260_left_eq box12112_1_gram260_right_eq box12112_1_gram261_checked box12112_1_gram264_checked

def box12112_1_gram256 : Tree 12 := .split 5 0x75637683516265326132 2 8 (-180405787128448) box12112_1_gram257 box12112_1_gram260
private theorem box12112_1_gram256_checked : box12112_1_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram250_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram256_run box12112_1_gram256_left_eq box12112_1_gram256_right_eq box12112_1_gram257_checked box12112_1_gram260_checked

def box12112_1_gram250 : Tree 12 := .split 2 0x72832130 3 6 (34148023756720) box12112_1_gram251 box12112_1_gram256
private theorem box12112_1_gram250_checked : box12112_1_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram249_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram250_run box12112_1_gram250_left_eq box12112_1_gram250_right_eq box12112_1_gram251_checked box12112_1_gram256_checked

private def box12112_1_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram249_right.bind (run row12112Orientation.signs 32 0x819691a461a49183a6536582a372a1729362a721a3218690648092869086a25390628491a32186906098a3b7b387a387a19486929382a172906292719071a94182314031a72160987285906591837183b873869295825082a1729362863281327032927190718231903175218130a285728591837183b372815280525132703250324391823175215120a1947283918350639362653281326132513260329271823172302130))).map Grid.toRows)
private def box12112_1_gram265_run0 : Option (Grid 12) := box12112_1_gram265_run0Rows.map Grid.ofRows
private theorem box12112_1_gram265_run0_eq : (box12112_1_gram249_right.bind (run row12112Orientation.signs 32 0x819691a461a49183a6536582a372a1729362a721a3218690648092869086a25390628491a32186906098a3b7b387a387a19486929382a172906292719071a94182314031a72160987285906591837183b873869295825082a1729362863281327032927190718231903175218130a285728591837183b372815280525132703250324391823175215120a1947283918350639362653281326132513260329271823172302130)) = box12112_1_gram265_run0 := by decide +kernel

private def box12112_1_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram265_run0.bind (run row12112Orientation.signs 32 0x819691a461a49183a6536582a372a1729362a721a3218690648092869086a25390628491a32186906098a3b7b387a387a19486929382a172906292719071a94182314031a72160987285906591837183b873869295825082a172936286328132703292719071))).map Grid.toRows)
private def box12112_1_gram265_run32 : Option (Grid 12) := box12112_1_gram265_run32Rows.map Grid.ofRows
private theorem box12112_1_gram265_run32_eq : (box12112_1_gram265_run0.bind (run row12112Orientation.signs 32 0x819691a461a49183a6536582a372a1729362a721a3218690648092869086a25390628491a32186906098a3b7b387a387a19486929382a172906292719071a94182314031a72160987285906591837183b873869295825082a172936286328132703292719071)) = box12112_1_gram265_run32 := by decide +kernel

private def box12112_1_gram265_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram265_run32.bind (run row12112Orientation.signs 19 0x819691a461a49183a6536582a372a1729362a721a3218690648092869086a25390628491a321))).map Grid.toRows)
private def box12112_1_gram265_run64 : Option (Grid 12) := box12112_1_gram265_run64Rows.map Grid.ofRows
private theorem box12112_1_gram265_run64_eq : (box12112_1_gram265_run32.bind (run row12112Orientation.signs 19 0x819691a461a49183a6536582a372a1729362a721a3218690648092869086a25390628491a321)) = box12112_1_gram265_run64 := by decide +kernel

private theorem box12112_1_gram265_run : box12112_1_gram249_right.bind (run row12112Orientation.signs 83 0x819691a461a49183a6536582a372a1729362a721a3218690648092869086a25390628491a32186906098a3b7b387a387a19486929382a172906292719071a94182314031a72160987285906591837183b873869295825082a1729362863281327032927190718231903175218130a285728591837183b372815280525132703250324391823175215120a1947283918350639362653281326132513260329271823172302130) = box12112_1_gram265_run64 :=
  run_from_eq row12112Orientation.signs 32 51 0x819691a461a49183a6536582a372a1729362a721a3218690648092869086a25390628491a32186906098a3b7b387a387a19486929382a172906292719071a94182314031a72160987285906591837183b873869295825082a1729362863281327032927190718231903175218130a285728591837183b372815280525132703250324391823175215120a1947283918350639362653281326132513260329271823172302130 box12112_1_gram265_run0_eq (run_from_eq row12112Orientation.signs 32 19 0x819691a461a49183a6536582a372a1729362a721a3218690648092869086a25390628491a32186906098a3b7b387a387a19486929382a172906292719071a94182314031a72160987285906591837183b873869295825082a172936286328132703292719071 box12112_1_gram265_run32_eq (box12112_1_gram265_run64_eq))

def box12112_1_gram265 : Tree 12 := .close 83 0x819691a461a49183a6536582a372a1729362a721a3218690648092869086a25390628491a32186906098a3b7b387a387a19486929382a172906292719071a94182314031a72160987285906591837183b873869295825082a1729362863281327032927190718231903175218130a285728591837183b372815280525132703250324391823175215120a1947283918350639362653281326132513260329271823172302130
private theorem box12112_1_gram265_checked : box12112_1_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram249_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram265_run (by decide +kernel)

def box12112_1_gram249 : Tree 12 := .split 2 0x86527280 2 3 (45718393557831) box12112_1_gram250 box12112_1_gram265
theorem box12112_1_gram249_checked : box12112_1_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram248_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram249_run box12112_1_gram249_left_eq box12112_1_gram249_right_eq box12112_1_gram250_checked box12112_1_gram265_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
