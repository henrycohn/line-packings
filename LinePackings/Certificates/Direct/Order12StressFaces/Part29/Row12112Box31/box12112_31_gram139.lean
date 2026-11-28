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
private def box12112_31_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram125_right.bind (run row12112Orientation.signs 4 0xb165867365326132))).map Grid.toRows)
private def box12112_31_gram139_run0 : Option (Grid 12) := box12112_31_gram139_run0Rows.map Grid.ofRows
private theorem box12112_31_gram139_run0_eq : (box12112_31_gram125_right.bind (run row12112Orientation.signs 4 0xb165867365326132)) = box12112_31_gram139_run0 := by decide +kernel

private theorem box12112_31_gram139_run : box12112_31_gram125_right.bind (run row12112Orientation.signs 4 0xb165867365326132) = box12112_31_gram139_run0 :=
  box12112_31_gram139_run0_eq

private def box12112_31_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram139_run0 0 0 2 8 (-149451989661431) false).map Grid.toRows)
private def box12112_31_gram139_left : Option (Grid 12) := box12112_31_gram139_leftRows.map Grid.ofRows
private theorem box12112_31_gram139_left_eq : splitChild? row12112Orientation.signs box12112_31_gram139_run0 0 0 2 8 (-149451989661431) false = box12112_31_gram139_left := by decide +kernel

private def box12112_31_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram139_run0 0 0 2 8 (-149451989661431) true).map Grid.toRows)
private def box12112_31_gram139_right : Option (Grid 12) := box12112_31_gram139_rightRows.map Grid.ofRows
private theorem box12112_31_gram139_right_eq : splitChild? row12112Orientation.signs box12112_31_gram139_run0 0 0 2 8 (-149451989661431) true = box12112_31_gram139_right := by decide +kernel

private def box12112_31_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram139_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_31_gram140_run0 : Option (Grid 12) := box12112_31_gram140_run0Rows.map Grid.ofRows
private theorem box12112_31_gram140_run0_eq : (box12112_31_gram139_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_31_gram140_run0 := by decide +kernel

private theorem box12112_31_gram140_run : box12112_31_gram139_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_31_gram140_run0 :=
  box12112_31_gram140_run0_eq

private def box12112_31_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram140_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram140_left : Option (Grid 12) := box12112_31_gram140_leftRows.map Grid.ofRows
private theorem box12112_31_gram140_left_eq : splitChild? row12112Orientation.signs box12112_31_gram140_run0 0 0 2 3 (36331608302049) false = box12112_31_gram140_left := by decide +kernel

private def box12112_31_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram140_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram140_right : Option (Grid 12) := box12112_31_gram140_rightRows.map Grid.ofRows
private theorem box12112_31_gram140_right_eq : splitChild? row12112Orientation.signs box12112_31_gram140_run0 0 0 2 3 (36331608302049) true = box12112_31_gram140_right := by decide +kernel

private def box12112_31_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram140_left.bind (run row12112Orientation.signs 8 0x91727132928672857283863275322130))).map Grid.toRows)
private def box12112_31_gram141_run0 : Option (Grid 12) := box12112_31_gram141_run0Rows.map Grid.ofRows
private theorem box12112_31_gram141_run0_eq : (box12112_31_gram140_left.bind (run row12112Orientation.signs 8 0x91727132928672857283863275322130)) = box12112_31_gram141_run0 := by decide +kernel

private theorem box12112_31_gram141_run : box12112_31_gram140_left.bind (run row12112Orientation.signs 8 0x91727132928672857283863275322130) = box12112_31_gram141_run0 :=
  box12112_31_gram141_run0_eq

private def box12112_31_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram141_run0 0 0 3 6 (-30487128557609) false).map Grid.toRows)
private def box12112_31_gram141_left : Option (Grid 12) := box12112_31_gram141_leftRows.map Grid.ofRows
private theorem box12112_31_gram141_left_eq : splitChild? row12112Orientation.signs box12112_31_gram141_run0 0 0 3 6 (-30487128557609) false = box12112_31_gram141_left := by decide +kernel

private def box12112_31_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram141_run0 0 0 3 6 (-30487128557609) true).map Grid.toRows)
private def box12112_31_gram141_right : Option (Grid 12) := box12112_31_gram141_rightRows.map Grid.ofRows
private theorem box12112_31_gram141_right_eq : splitChild? row12112Orientation.signs box12112_31_gram141_run0 0 0 3 6 (-30487128557609) true = box12112_31_gram141_right := by decide +kernel

private def box12112_31_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram141_left.bind (run row12112Orientation.signs 4 0x9071867361326032))).map Grid.toRows)
private def box12112_31_gram142_run0 : Option (Grid 12) := box12112_31_gram142_run0Rows.map Grid.ofRows
private theorem box12112_31_gram142_run0_eq : (box12112_31_gram141_left.bind (run row12112Orientation.signs 4 0x9071867361326032)) = box12112_31_gram142_run0 := by decide +kernel

private theorem box12112_31_gram142_run : box12112_31_gram141_left.bind (run row12112Orientation.signs 4 0x9071867361326032) = box12112_31_gram142_run0 :=
  box12112_31_gram142_run0_eq

private def box12112_31_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram142_run0 0 0 2 8 (-154350241123550) false).map Grid.toRows)
private def box12112_31_gram142_left : Option (Grid 12) := box12112_31_gram142_leftRows.map Grid.ofRows
private theorem box12112_31_gram142_left_eq : splitChild? row12112Orientation.signs box12112_31_gram142_run0 0 0 2 8 (-154350241123550) false = box12112_31_gram142_left := by decide +kernel

private def box12112_31_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram142_run0 0 0 2 8 (-154350241123550) true).map Grid.toRows)
private def box12112_31_gram142_right : Option (Grid 12) := box12112_31_gram142_rightRows.map Grid.ofRows
private theorem box12112_31_gram142_right_eq : splitChild? row12112Orientation.signs box12112_31_gram142_run0 0 0 2 8 (-154350241123550) true = box12112_31_gram142_right := by decide +kernel

private def box12112_31_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram142_left.bind (run row12112Orientation.signs 32 0xa3b7a194a984426343218490439842634081907143618490431042104398917693659065b26381639582648140819271849040819071403143986197917697837132703284919176728593659065816395827532653271324391927161979286b3769176a28593657683728395825382508286328032))).map Grid.toRows)
private def box12112_31_gram143_run0 : Option (Grid 12) := box12112_31_gram143_run0Rows.map Grid.ofRows
private theorem box12112_31_gram143_run0_eq : (box12112_31_gram142_left.bind (run row12112Orientation.signs 32 0xa3b7a194a984426343218490439842634081907143618490431042104398917693659065b26381639582648140819271849040819071403143986197917697837132703284919176728593659065816395827532653271324391927161979286b3769176a28593657683728395825382508286328032)) = box12112_31_gram143_run0 := by decide +kernel

private def box12112_31_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram143_run0.bind (run row12112Orientation.signs 27 0xa3b7a194a984426343218490439842634081907143618490431042104398917693659065b26381639582648140819271849040819071))).map Grid.toRows)
private def box12112_31_gram143_run32 : Option (Grid 12) := box12112_31_gram143_run32Rows.map Grid.ofRows
private theorem box12112_31_gram143_run32_eq : (box12112_31_gram143_run0.bind (run row12112Orientation.signs 27 0xa3b7a194a984426343218490439842634081907143618490431042104398917693659065b26381639582648140819271849040819071)) = box12112_31_gram143_run32 := by decide +kernel

private theorem box12112_31_gram143_run : box12112_31_gram142_left.bind (run row12112Orientation.signs 59 0xa3b7a194a984426343218490439842634081907143618490431042104398917693659065b26381639582648140819271849040819071403143986197917697837132703284919176728593659065816395827532653271324391927161979286b3769176a28593657683728395825382508286328032) = box12112_31_gram143_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0xa3b7a194a984426343218490439842634081907143618490431042104398917693659065b26381639582648140819271849040819071403143986197917697837132703284919176728593659065816395827532653271324391927161979286b3769176a28593657683728395825382508286328032 box12112_31_gram143_run0_eq (box12112_31_gram143_run32_eq)

private def box12112_31_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram143_run32 0 0 2 3 (33378856215019) false).map Grid.toRows)
private def box12112_31_gram143_left : Option (Grid 12) := box12112_31_gram143_leftRows.map Grid.ofRows
private theorem box12112_31_gram143_left_eq : splitChild? row12112Orientation.signs box12112_31_gram143_run32 0 0 2 3 (33378856215019) false = box12112_31_gram143_left := by decide +kernel

private def box12112_31_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram143_run32 0 0 2 3 (33378856215019) true).map Grid.toRows)
private def box12112_31_gram143_right : Option (Grid 12) := box12112_31_gram143_rightRows.map Grid.ofRows
private theorem box12112_31_gram143_right_eq : splitChild? row12112Orientation.signs box12112_31_gram143_run32 0 0 2 3 (33378856215019) true = box12112_31_gram143_right := by decide +kernel

private def box12112_31_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram143_left.bind (run row12112Orientation.signs 32 0x61b7b1a4a164b163a653b372a37264324271a321432174ba4398a1b79365b1a4a194a984b2634263b163a2539582b372a17276326532b432b13271326481a3414231a721432184904398a3b792869086b376936561947683648392837283b26342638163a25395825382b372a17286326532643271326132803260329271a3414231a72143212130))).map Grid.toRows)
private def box12112_31_gram144_run0 : Option (Grid 12) := box12112_31_gram144_run0Rows.map Grid.ofRows
private theorem box12112_31_gram144_run0_eq : (box12112_31_gram143_left.bind (run row12112Orientation.signs 32 0x61b7b1a4a164b163a653b372a37264324271a321432174ba4398a1b79365b1a4a194a984b2634263b163a2539582b372a17276326532b432b13271326481a3414231a721432184904398a3b792869086b376936561947683648392837283b26342638163a25395825382b372a17286326532643271326132803260329271a3414231a72143212130)) = box12112_31_gram144_run0 := by decide +kernel

private def box12112_31_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram144_run0.bind (run row12112Orientation.signs 32 0x61b7b1a4a164b163a653b372a37264324271a321432174ba4398a1b79365b1a4a194a984b2634263b163a2539582b372a17276326532b432b13271326481a3414231a72143218490))).map Grid.toRows)
private def box12112_31_gram144_run32 : Option (Grid 12) := box12112_31_gram144_run32Rows.map Grid.ofRows
private theorem box12112_31_gram144_run32_eq : (box12112_31_gram144_run0.bind (run row12112Orientation.signs 32 0x61b7b1a4a164b163a653b372a37264324271a321432174ba4398a1b79365b1a4a194a984b2634263b163a2539582b372a17276326532b432b13271326481a3414231a72143218490)) = box12112_31_gram144_run32 := by decide +kernel

private def box12112_31_gram144_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram144_run32.bind (run row12112Orientation.signs 4 0x61b7b1a4a164b163))).map Grid.toRows)
private def box12112_31_gram144_run64 : Option (Grid 12) := box12112_31_gram144_run64Rows.map Grid.ofRows
private theorem box12112_31_gram144_run64_eq : (box12112_31_gram144_run32.bind (run row12112Orientation.signs 4 0x61b7b1a4a164b163)) = box12112_31_gram144_run64 := by decide +kernel

private theorem box12112_31_gram144_run : box12112_31_gram143_left.bind (run row12112Orientation.signs 68 0x61b7b1a4a164b163a653b372a37264324271a321432174ba4398a1b79365b1a4a194a984b2634263b163a2539582b372a17276326532b432b13271326481a3414231a721432184904398a3b792869086b376936561947683648392837283b26342638163a25395825382b372a17286326532643271326132803260329271a3414231a72143212130) = box12112_31_gram144_run64 :=
  run_from_eq row12112Orientation.signs 32 36 0x61b7b1a4a164b163a653b372a37264324271a321432174ba4398a1b79365b1a4a194a984b2634263b163a2539582b372a17276326532b432b13271326481a3414231a721432184904398a3b792869086b376936561947683648392837283b26342638163a25395825382b372a17286326532643271326132803260329271a3414231a72143212130 box12112_31_gram144_run0_eq (run_from_eq row12112Orientation.signs 32 4 0x61b7b1a4a164b163a653b372a37264324271a321432174ba4398a1b79365b1a4a194a984b2634263b163a2539582b372a17276326532b432b13271326481a3414231a72143218490 box12112_31_gram144_run32_eq (box12112_31_gram144_run64_eq))

def box12112_31_gram144 : Tree 12 := .close 68 0x61b7b1a4a164b163a653b372a37264324271a321432174ba4398a1b79365b1a4a194a984b2634263b163a2539582b372a17276326532b432b13271326481a3414231a721432184904398a3b792869086b376936561947683648392837283b26342638163a25395825382b372a17286326532643271326132803260329271a3414231a72143212130
private theorem box12112_31_gram144_checked : box12112_31_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram143_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram144_run (by decide +kernel)

private def box12112_31_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram143_right.bind (run row12112Orientation.signs 12 0x619881966194869286326432813261329271423143212130))).map Grid.toRows)
private def box12112_31_gram145_run0 : Option (Grid 12) := box12112_31_gram145_run0Rows.map Grid.ofRows
private theorem box12112_31_gram145_run0_eq : (box12112_31_gram143_right.bind (run row12112Orientation.signs 12 0x619881966194869286326432813261329271423143212130)) = box12112_31_gram145_run0 := by decide +kernel

private theorem box12112_31_gram145_run : box12112_31_gram143_right.bind (run row12112Orientation.signs 12 0x619881966194869286326432813261329271423143212130) = box12112_31_gram145_run0 :=
  box12112_31_gram145_run0_eq

def box12112_31_gram145 : Tree 12 := .close 12 0x619881966194869286326432813261329271423143212130
private theorem box12112_31_gram145_checked : box12112_31_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram143_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram145_run (by decide +kernel)

def box12112_31_gram143 : Tree 12 := .split 59 0xa3b7a194a984426343218490439842634081907143618490431042104398917693659065b26381639582648140819271849040819071403143986197917697837132703284919176728593659065816395827532653271324391927161979286b3769176a28593657683728395825382508286328032 2 3 (33378856215019) box12112_31_gram144 box12112_31_gram145
private theorem box12112_31_gram143_checked : box12112_31_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram142_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram143_run box12112_31_gram143_left_eq box12112_31_gram143_right_eq box12112_31_gram144_checked box12112_31_gram145_checked

private def box12112_31_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram142_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a194b563b872b372b132b481a9418490a150a0b8a8b5b1a5b563b263b163b063b872b372b172a05284914081a0519031403143989365a194b863b26351639582b372917250626532813271328491927192869086b2769176906576837283816395825382508286328032))).map Grid.toRows)
private def box12112_31_gram146_run0 : Option (Grid 12) := box12112_31_gram146_run0Rows.map Grid.ofRows
private theorem box12112_31_gram146_run0_eq : (box12112_31_gram142_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a194b563b872b372b132b481a9418490a150a0b8a8b5b1a5b563b263b163b063b872b372b172a05284914081a0519031403143989365a194b863b26351639582b372917250626532813271328491927192869086b2769176906576837283816395825382508286328032)) = box12112_31_gram146_run0 := by decide +kernel

private def box12112_31_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram146_run0.bind (run row12112Orientation.signs 25 0x51baa1b8a8b5b1a4a194b563b872b372b132b481a9418490a150a0b8a8b5b1a5b563b263b163b063b872b372b172a0528491))).map Grid.toRows)
private def box12112_31_gram146_run32 : Option (Grid 12) := box12112_31_gram146_run32Rows.map Grid.ofRows
private theorem box12112_31_gram146_run32_eq : (box12112_31_gram146_run0.bind (run row12112Orientation.signs 25 0x51baa1b8a8b5b1a4a194b563b872b372b132b481a9418490a150a0b8a8b5b1a5b563b263b163b063b872b372b172a0528491)) = box12112_31_gram146_run32 := by decide +kernel

private theorem box12112_31_gram146_run : box12112_31_gram142_right.bind (run row12112Orientation.signs 57 0x51baa1b8a8b5b1a4a194b563b872b372b132b481a9418490a150a0b8a8b5b1a5b563b263b163b063b872b372b172a05284914081a0519031403143989365a194b863b26351639582b372917250626532813271328491927192869086b2769176906576837283816395825382508286328032) = box12112_31_gram146_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0x51baa1b8a8b5b1a4a194b563b872b372b132b481a9418490a150a0b8a8b5b1a5b563b263b163b063b872b372b172a05284914081a0519031403143989365a194b863b26351639582b372917250626532813271328491927192869086b2769176906576837283816395825382508286328032 box12112_31_gram146_run0_eq (box12112_31_gram146_run32_eq)

def box12112_31_gram146 : Tree 12 := .close 57 0x51baa1b8a8b5b1a4a194b563b872b372b132b481a9418490a150a0b8a8b5b1a5b563b263b163b063b872b372b172a05284914081a0519031403143989365a194b863b26351639582b372917250626532813271328491927192869086b2769176906576837283816395825382508286328032
private theorem box12112_31_gram146_checked : box12112_31_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram142_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram146_run (by decide +kernel)

def box12112_31_gram142 : Tree 12 := .split 4 0x9071867361326032 2 8 (-154350241123550) box12112_31_gram143 box12112_31_gram146
private theorem box12112_31_gram142_checked : box12112_31_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram141_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram142_run box12112_31_gram142_left_eq box12112_31_gram142_right_eq box12112_31_gram143_checked box12112_31_gram146_checked

private def box12112_31_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram141_right.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_31_gram147_run0 : Option (Grid 12) := box12112_31_gram147_run0Rows.map Grid.ofRows
private theorem box12112_31_gram147_run0_eq : (box12112_31_gram141_right.bind (run row12112Orientation.signs 1 0x6132)) = box12112_31_gram147_run0 := by decide +kernel

private theorem box12112_31_gram147_run : box12112_31_gram141_right.bind (run row12112Orientation.signs 1 0x6132) = box12112_31_gram147_run0 :=
  box12112_31_gram147_run0_eq

private def box12112_31_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram147_run0 0 0 2 8 (-154350241123550) false).map Grid.toRows)
private def box12112_31_gram147_left : Option (Grid 12) := box12112_31_gram147_leftRows.map Grid.ofRows
private theorem box12112_31_gram147_left_eq : splitChild? row12112Orientation.signs box12112_31_gram147_run0 0 0 2 8 (-154350241123550) false = box12112_31_gram147_left := by decide +kernel

private def box12112_31_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram147_run0 0 0 2 8 (-154350241123550) true).map Grid.toRows)
private def box12112_31_gram147_right : Option (Grid 12) := box12112_31_gram147_rightRows.map Grid.ofRows
private theorem box12112_31_gram147_right_eq : splitChild? row12112Orientation.signs box12112_31_gram147_run0 0 0 2 8 (-154350241123550) true = box12112_31_gram147_right := by decide +kernel

private def box12112_31_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram147_left.bind (run row12112Orientation.signs 10 0xa194b26392869176a28576837283538250828632))).map Grid.toRows)
private def box12112_31_gram148_run0 : Option (Grid 12) := box12112_31_gram148_run0Rows.map Grid.ofRows
private theorem box12112_31_gram148_run0_eq : (box12112_31_gram147_left.bind (run row12112Orientation.signs 10 0xa194b26392869176a28576837283538250828632)) = box12112_31_gram148_run0 := by decide +kernel

private theorem box12112_31_gram148_run : box12112_31_gram147_left.bind (run row12112Orientation.signs 10 0xa194b26392869176a28576837283538250828632) = box12112_31_gram148_run0 :=
  box12112_31_gram148_run0_eq

private def box12112_31_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram148_run0 0 0 2 3 (33378856215019) false).map Grid.toRows)
private def box12112_31_gram148_left : Option (Grid 12) := box12112_31_gram148_leftRows.map Grid.ofRows
private theorem box12112_31_gram148_left_eq : splitChild? row12112Orientation.signs box12112_31_gram148_run0 0 0 2 3 (33378856215019) false = box12112_31_gram148_left := by decide +kernel

private def box12112_31_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram148_run0 0 0 2 3 (33378856215019) true).map Grid.toRows)
private def box12112_31_gram148_right : Option (Grid 12) := box12112_31_gram148_rightRows.map Grid.ofRows
private theorem box12112_31_gram148_right_eq : splitChild? row12112Orientation.signs box12112_31_gram148_run0 0 0 2 3 (33378856215019) true = box12112_31_gram148_right := by decide +kernel

private def box12112_31_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram148_left.bind (run row12112Orientation.signs 32 0x65415421645054ba51baa1b8b49654964296a8b5b1a5a1946194b563b1639582b972b872b372b172b832648140819271a941849090659783b26351639582b372a172917250626532813271325132849140819271907140519286b27691769365906576837283b2638163516395825382b372506286327632653281327132613280327032603292712130))).map Grid.toRows)
private def box12112_31_gram149_run0 : Option (Grid 12) := box12112_31_gram149_run0Rows.map Grid.ofRows
private theorem box12112_31_gram149_run0_eq : (box12112_31_gram148_left.bind (run row12112Orientation.signs 32 0x65415421645054ba51baa1b8b49654964296a8b5b1a5a1946194b563b1639582b972b872b372b172b832648140819271a941849090659783b26351639582b372a172917250626532813271325132849140819271907140519286b27691769365906576837283b2638163516395825382b372506286327632653281327132613280327032603292712130)) = box12112_31_gram149_run0 := by decide +kernel

private def box12112_31_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram149_run0.bind (run row12112Orientation.signs 32 0x65415421645054ba51baa1b8b49654964296a8b5b1a5a1946194b563b1639582b972b872b372b172b832648140819271a941849090659783b26351639582b372a1729172506265328132))).map Grid.toRows)
private def box12112_31_gram149_run32 : Option (Grid 12) := box12112_31_gram149_run32Rows.map Grid.ofRows
private theorem box12112_31_gram149_run32_eq : (box12112_31_gram149_run0.bind (run row12112Orientation.signs 32 0x65415421645054ba51baa1b8b49654964296a8b5b1a5a1946194b563b1639582b972b872b372b172b832648140819271a941849090659783b26351639582b372a1729172506265328132)) = box12112_31_gram149_run32 := by decide +kernel

private def box12112_31_gram149_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram149_run32.bind (run row12112Orientation.signs 5 0x65415421645054ba51ba))).map Grid.toRows)
private def box12112_31_gram149_run64 : Option (Grid 12) := box12112_31_gram149_run64Rows.map Grid.ofRows
private theorem box12112_31_gram149_run64_eq : (box12112_31_gram149_run32.bind (run row12112Orientation.signs 5 0x65415421645054ba51ba)) = box12112_31_gram149_run64 := by decide +kernel

private theorem box12112_31_gram149_run : box12112_31_gram148_left.bind (run row12112Orientation.signs 69 0x65415421645054ba51baa1b8b49654964296a8b5b1a5a1946194b563b1639582b972b872b372b172b832648140819271a941849090659783b26351639582b372a172917250626532813271325132849140819271907140519286b27691769365906576837283b2638163516395825382b372506286327632653281327132613280327032603292712130) = box12112_31_gram149_run64 :=
  run_from_eq row12112Orientation.signs 32 37 0x65415421645054ba51baa1b8b49654964296a8b5b1a5a1946194b563b1639582b972b872b372b172b832648140819271a941849090659783b26351639582b372a172917250626532813271325132849140819271907140519286b27691769365906576837283b2638163516395825382b372506286327632653281327132613280327032603292712130 box12112_31_gram149_run0_eq (run_from_eq row12112Orientation.signs 32 5 0x65415421645054ba51baa1b8b49654964296a8b5b1a5a1946194b563b1639582b972b872b372b172b832648140819271a941849090659783b26351639582b372a1729172506265328132 box12112_31_gram149_run32_eq (box12112_31_gram149_run64_eq))

def box12112_31_gram149 : Tree 12 := .close 69 0x65415421645054ba51baa1b8b49654964296a8b5b1a5a1946194b563b1639582b972b872b372b172b832648140819271a941849090659783b26351639582b372a172917250626532813271325132849140819271907140519286b27691769365906576837283b2638163516395825382b372506286327632653281327132613280327032603292712130
private theorem box12112_31_gram149_checked : box12112_31_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram148_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram149_run (by decide +kernel)

private def box12112_31_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram148_right.bind (run row12112Orientation.signs 27 0x946164314321439861984296819664839183936286918491439161978196928676839183936286528632653281327132613292712130))).map Grid.toRows)
private def box12112_31_gram150_run0 : Option (Grid 12) := box12112_31_gram150_run0Rows.map Grid.ofRows
private theorem box12112_31_gram150_run0_eq : (box12112_31_gram148_right.bind (run row12112Orientation.signs 27 0x946164314321439861984296819664839183936286918491439161978196928676839183936286528632653281327132613292712130)) = box12112_31_gram150_run0 := by decide +kernel

private theorem box12112_31_gram150_run : box12112_31_gram148_right.bind (run row12112Orientation.signs 27 0x946164314321439861984296819664839183936286918491439161978196928676839183936286528632653281327132613292712130) = box12112_31_gram150_run0 :=
  box12112_31_gram150_run0_eq

def box12112_31_gram150 : Tree 12 := .close 27 0x946164314321439861984296819664839183936286918491439161978196928676839183936286528632653281327132613292712130
private theorem box12112_31_gram150_checked : box12112_31_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram148_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram150_run (by decide +kernel)

def box12112_31_gram148 : Tree 12 := .split 10 0xa194b26392869176a28576837283538250828632 2 3 (33378856215019) box12112_31_gram149 box12112_31_gram150
private theorem box12112_31_gram148_checked : box12112_31_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram147_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram148_run box12112_31_gram148_left_eq box12112_31_gram148_right_eq box12112_31_gram149_checked box12112_31_gram150_checked

private def box12112_31_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram147_right.bind (run row12112Orientation.signs 24 0x51baa1b8a8b5b1a5b563b163b872b372b172a194b863b2635163b3729172653281329286b27676837283816353828632))).map Grid.toRows)
private def box12112_31_gram151_run0 : Option (Grid 12) := box12112_31_gram151_run0Rows.map Grid.ofRows
private theorem box12112_31_gram151_run0_eq : (box12112_31_gram147_right.bind (run row12112Orientation.signs 24 0x51baa1b8a8b5b1a5b563b163b872b372b172a194b863b2635163b3729172653281329286b27676837283816353828632)) = box12112_31_gram151_run0 := by decide +kernel

private theorem box12112_31_gram151_run : box12112_31_gram147_right.bind (run row12112Orientation.signs 24 0x51baa1b8a8b5b1a5b563b163b872b372b172a194b863b2635163b3729172653281329286b27676837283816353828632) = box12112_31_gram151_run0 :=
  box12112_31_gram151_run0_eq

def box12112_31_gram151 : Tree 12 := .close 24 0x51baa1b8a8b5b1a5b563b163b872b372b172a194b863b2635163b3729172653281329286b27676837283816353828632
private theorem box12112_31_gram151_checked : box12112_31_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram147_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram151_run (by decide +kernel)

def box12112_31_gram147 : Tree 12 := .split 1 0x6132 2 8 (-154350241123550) box12112_31_gram148 box12112_31_gram151
private theorem box12112_31_gram147_checked : box12112_31_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram141_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram147_run box12112_31_gram147_left_eq box12112_31_gram147_right_eq box12112_31_gram148_checked box12112_31_gram151_checked

def box12112_31_gram141 : Tree 12 := .split 8 0x91727132928672857283863275322130 3 6 (-30487128557609) box12112_31_gram142 box12112_31_gram147
private theorem box12112_31_gram141_checked : box12112_31_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram140_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram141_run box12112_31_gram141_left_eq box12112_31_gram141_right_eq box12112_31_gram142_checked box12112_31_gram147_checked

private def box12112_31_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram140_right.bind (run row12112Orientation.signs 22 0x6194649164816197978391837183936284919271819692869176768391728152863281327132613251322130))).map Grid.toRows)
private def box12112_31_gram152_run0 : Option (Grid 12) := box12112_31_gram152_run0Rows.map Grid.ofRows
private theorem box12112_31_gram152_run0_eq : (box12112_31_gram140_right.bind (run row12112Orientation.signs 22 0x6194649164816197978391837183936284919271819692869176768391728152863281327132613251322130)) = box12112_31_gram152_run0 := by decide +kernel

private theorem box12112_31_gram152_run : box12112_31_gram140_right.bind (run row12112Orientation.signs 22 0x6194649164816197978391837183936284919271819692869176768391728152863281327132613251322130) = box12112_31_gram152_run0 :=
  box12112_31_gram152_run0_eq

def box12112_31_gram152 : Tree 12 := .close 22 0x6194649164816197978391837183936284919271819692869176768391728152863281327132613251322130
private theorem box12112_31_gram152_checked : box12112_31_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram140_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram152_run (by decide +kernel)

def box12112_31_gram140 : Tree 12 := .split 1 0x7283 2 3 (36331608302049) box12112_31_gram141 box12112_31_gram152
private theorem box12112_31_gram140_checked : box12112_31_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram139_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram140_run box12112_31_gram140_left_eq box12112_31_gram140_right_eq box12112_31_gram141_checked box12112_31_gram152_checked

private def box12112_31_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram139_right.bind (run row12112Orientation.signs 3 0x816386328652))).map Grid.toRows)
private def box12112_31_gram153_run0 : Option (Grid 12) := box12112_31_gram153_run0Rows.map Grid.ofRows
private theorem box12112_31_gram153_run0_eq : (box12112_31_gram139_right.bind (run row12112Orientation.signs 3 0x816386328652)) = box12112_31_gram153_run0 := by decide +kernel

private theorem box12112_31_gram153_run : box12112_31_gram139_right.bind (run row12112Orientation.signs 3 0x816386328652) = box12112_31_gram153_run0 :=
  box12112_31_gram153_run0_eq

private def box12112_31_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram153_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram153_left : Option (Grid 12) := box12112_31_gram153_leftRows.map Grid.ofRows
private theorem box12112_31_gram153_left_eq : splitChild? row12112Orientation.signs box12112_31_gram153_run0 0 0 2 3 (36331608302049) false = box12112_31_gram153_left := by decide +kernel

private def box12112_31_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram153_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram153_right : Option (Grid 12) := box12112_31_gram153_rightRows.map Grid.ofRows
private theorem box12112_31_gram153_right_eq : splitChild? row12112Orientation.signs box12112_31_gram153_run0 0 0 2 3 (36331608302049) true = box12112_31_gram153_right := by decide +kernel

private def box12112_31_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram153_left.bind (run row12112Orientation.signs 32 0x2051503151baa1b8a8b5b1a5b832b532b132a180a150a0b8a8b5b263b063b372b832b532a051a150a0b8a8b5b563b263b063b372b832b032a051b263b372a1948073b2635163b37291725062a05265327132513270329286b27676837283538250628632653281326132603250322130))).map Grid.toRows)
private def box12112_31_gram154_run0 : Option (Grid 12) := box12112_31_gram154_run0Rows.map Grid.ofRows
private theorem box12112_31_gram154_run0_eq : (box12112_31_gram153_left.bind (run row12112Orientation.signs 32 0x2051503151baa1b8a8b5b1a5b832b532b132a180a150a0b8a8b5b263b063b372b832b532a051a150a0b8a8b5b563b263b063b372b832b032a051b263b372a1948073b2635163b37291725062a05265327132513270329286b27676837283538250628632653281326132603250322130)) = box12112_31_gram154_run0 := by decide +kernel

private def box12112_31_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram154_run0.bind (run row12112Orientation.signs 24 0x2051503151baa1b8a8b5b1a5b832b532b132a180a150a0b8a8b5b263b063b372b832b532a051a150a0b8a8b5b563b263))).map Grid.toRows)
private def box12112_31_gram154_run32 : Option (Grid 12) := box12112_31_gram154_run32Rows.map Grid.ofRows
private theorem box12112_31_gram154_run32_eq : (box12112_31_gram154_run0.bind (run row12112Orientation.signs 24 0x2051503151baa1b8a8b5b1a5b832b532b132a180a150a0b8a8b5b263b063b372b832b532a051a150a0b8a8b5b563b263)) = box12112_31_gram154_run32 := by decide +kernel

private theorem box12112_31_gram154_run : box12112_31_gram153_left.bind (run row12112Orientation.signs 56 0x2051503151baa1b8a8b5b1a5b832b532b132a180a150a0b8a8b5b263b063b372b832b532a051a150a0b8a8b5b563b263b063b372b832b032a051b263b372a1948073b2635163b37291725062a05265327132513270329286b27676837283538250628632653281326132603250322130) = box12112_31_gram154_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0x2051503151baa1b8a8b5b1a5b832b532b132a180a150a0b8a8b5b263b063b372b832b532a051a150a0b8a8b5b563b263b063b372b832b032a051b263b372a1948073b2635163b37291725062a05265327132513270329286b27676837283538250628632653281326132603250322130 box12112_31_gram154_run0_eq (box12112_31_gram154_run32_eq)

def box12112_31_gram154 : Tree 12 := .close 56 0x2051503151baa1b8a8b5b1a5b832b532b132a180a150a0b8a8b5b263b063b372b832b532a051a150a0b8a8b5b563b263b063b372b832b032a051b263b372a1948073b2635163b37291725062a05265327132513270329286b27676837283538250628632653281326132603250322130
private theorem box12112_31_gram154_checked : box12112_31_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram153_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram154_run (by decide +kernel)

private def box12112_31_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram153_right.bind (run row12112Orientation.signs 32 0xb372b3424281846143218490429642936483b263b37293629062408192714361b263b37284914391b263b3729172936271329286b2767683728386328132613260322130))).map Grid.toRows)
private def box12112_31_gram155_run0 : Option (Grid 12) := box12112_31_gram155_run0Rows.map Grid.ofRows
private theorem box12112_31_gram155_run0_eq : (box12112_31_gram153_right.bind (run row12112Orientation.signs 32 0xb372b3424281846143218490429642936483b263b37293629062408192714361b263b37284914391b263b3729172936271329286b2767683728386328132613260322130)) = box12112_31_gram155_run0 := by decide +kernel

private def box12112_31_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram155_run0.bind (run row12112Orientation.signs 2 0xb372b342))).map Grid.toRows)
private def box12112_31_gram155_run32 : Option (Grid 12) := box12112_31_gram155_run32Rows.map Grid.ofRows
private theorem box12112_31_gram155_run32_eq : (box12112_31_gram155_run0.bind (run row12112Orientation.signs 2 0xb372b342)) = box12112_31_gram155_run32 := by decide +kernel

private theorem box12112_31_gram155_run : box12112_31_gram153_right.bind (run row12112Orientation.signs 34 0xb372b3424281846143218490429642936483b263b37293629062408192714361b263b37284914391b263b3729172936271329286b2767683728386328132613260322130) = box12112_31_gram155_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb372b3424281846143218490429642936483b263b37293629062408192714361b263b37284914391b263b3729172936271329286b2767683728386328132613260322130 box12112_31_gram155_run0_eq (box12112_31_gram155_run32_eq)

def box12112_31_gram155 : Tree 12 := .close 34 0xb372b3424281846143218490429642936483b263b37293629062408192714361b263b37284914391b263b3729172936271329286b2767683728386328132613260322130
private theorem box12112_31_gram155_checked : box12112_31_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram153_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram155_run (by decide +kernel)

def box12112_31_gram153 : Tree 12 := .split 3 0x816386328652 2 3 (36331608302049) box12112_31_gram154 box12112_31_gram155
private theorem box12112_31_gram153_checked : box12112_31_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram139_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram153_run box12112_31_gram153_left_eq box12112_31_gram153_right_eq box12112_31_gram154_checked box12112_31_gram155_checked

def box12112_31_gram139 : Tree 12 := .split 4 0xb165867365326132 2 8 (-149451989661431) box12112_31_gram140 box12112_31_gram153
theorem box12112_31_gram139_checked : box12112_31_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram125_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram139_run box12112_31_gram139_left_eq box12112_31_gram139_right_eq box12112_31_gram140_checked box12112_31_gram153_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
