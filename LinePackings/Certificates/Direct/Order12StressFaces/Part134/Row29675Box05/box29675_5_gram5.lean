module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box05.Bounds

/-! # Gram checks for row 29675 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram4_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_5_gram5_run0 : Option (Grid 12) := box29675_5_gram5_run0Rows.map Grid.ofRows
private theorem box29675_5_gram5_run0_eq : (box29675_5_gram4_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_5_gram5_run0 := by decide +kernel

private theorem box29675_5_gram5_run : box29675_5_gram4_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_5_gram5_run0 :=
  box29675_5_gram5_run0_eq

private def box29675_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram5_run0 0 0 1 8 (-65738790323292) false).map Grid.toRows)
private def box29675_5_gram5_left : Option (Grid 12) := box29675_5_gram5_leftRows.map Grid.ofRows
private theorem box29675_5_gram5_left_eq : splitChild? row29675Orientation.signs box29675_5_gram5_run0 0 0 1 8 (-65738790323292) false = box29675_5_gram5_left := by decide +kernel

private def box29675_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram5_run0 0 0 1 8 (-65738790323292) true).map Grid.toRows)
private def box29675_5_gram5_right : Option (Grid 12) := box29675_5_gram5_rightRows.map Grid.ofRows
private theorem box29675_5_gram5_right_eq : splitChild? row29675Orientation.signs box29675_5_gram5_run0 0 0 1 8 (-65738790323292) true = box29675_5_gram5_right := by decide +kernel

private def box29675_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram5_left.bind (run row29675Orientation.signs 2 0xb185b891))).map Grid.toRows)
private def box29675_5_gram6_run0 : Option (Grid 12) := box29675_5_gram6_run0Rows.map Grid.ofRows
private theorem box29675_5_gram6_run0_eq : (box29675_5_gram5_left.bind (run row29675Orientation.signs 2 0xb185b891)) = box29675_5_gram6_run0 := by decide +kernel

private theorem box29675_5_gram6_run : box29675_5_gram5_left.bind (run row29675Orientation.signs 2 0xb185b891) = box29675_5_gram6_run0 :=
  box29675_5_gram6_run0_eq

private def box29675_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram6_run0 0 0 0 8 (69132184190016) false).map Grid.toRows)
private def box29675_5_gram6_left : Option (Grid 12) := box29675_5_gram6_leftRows.map Grid.ofRows
private theorem box29675_5_gram6_left_eq : splitChild? row29675Orientation.signs box29675_5_gram6_run0 0 0 0 8 (69132184190016) false = box29675_5_gram6_left := by decide +kernel

private def box29675_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram6_run0 0 0 0 8 (69132184190016) true).map Grid.toRows)
private def box29675_5_gram6_right : Option (Grid 12) := box29675_5_gram6_rightRows.map Grid.ofRows
private theorem box29675_5_gram6_right_eq : splitChild? row29675Orientation.signs box29675_5_gram6_run0 0 0 0 8 (69132184190016) true = box29675_5_gram6_right := by decide +kernel

private def box29675_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram6_left.bind (run row29675Orientation.signs 14 0x861061a760a761876087718481746182708280727680718087408720))).map Grid.toRows)
private def box29675_5_gram7_run0 : Option (Grid 12) := box29675_5_gram7_run0Rows.map Grid.ofRows
private theorem box29675_5_gram7_run0_eq : (box29675_5_gram6_left.bind (run row29675Orientation.signs 14 0x861061a760a761876087718481746182708280727680718087408720)) = box29675_5_gram7_run0 := by decide +kernel

private theorem box29675_5_gram7_run : box29675_5_gram6_left.bind (run row29675Orientation.signs 14 0x861061a760a761876087718481746182708280727680718087408720) = box29675_5_gram7_run0 :=
  box29675_5_gram7_run0_eq

def box29675_5_gram7 : Tree 12 := .close 14 0x861061a760a761876087718481746182708280727680718087408720
private theorem box29675_5_gram7_checked : box29675_5_gram7.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box29675_5_gram7_run (by decide +kernel)

private def box29675_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram6_right.bind (run row29675Orientation.signs 2 0xa8748740))).map Grid.toRows)
private def box29675_5_gram8_run0 : Option (Grid 12) := box29675_5_gram8_run0Rows.map Grid.ofRows
private theorem box29675_5_gram8_run0_eq : (box29675_5_gram6_right.bind (run row29675Orientation.signs 2 0xa8748740)) = box29675_5_gram8_run0 := by decide +kernel

private theorem box29675_5_gram8_run : box29675_5_gram6_right.bind (run row29675Orientation.signs 2 0xa8748740) = box29675_5_gram8_run0 :=
  box29675_5_gram8_run0_eq

private def box29675_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram8_run0 0 0 1 8 (-89116408366095) false).map Grid.toRows)
private def box29675_5_gram8_left : Option (Grid 12) := box29675_5_gram8_leftRows.map Grid.ofRows
private theorem box29675_5_gram8_left_eq : splitChild? row29675Orientation.signs box29675_5_gram8_run0 0 0 1 8 (-89116408366095) false = box29675_5_gram8_left := by decide +kernel

private def box29675_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram8_run0 0 0 1 8 (-89116408366095) true).map Grid.toRows)
private def box29675_5_gram8_right : Option (Grid 12) := box29675_5_gram8_rightRows.map Grid.ofRows
private theorem box29675_5_gram8_right_eq : splitChild? row29675Orientation.signs box29675_5_gram8_run0 0 0 1 8 (-89116408366095) true = box29675_5_gram8_right := by decide +kernel

private def box29675_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram8_left.bind (run row29675Orientation.signs 5 0xb485b185b89154819281))).map Grid.toRows)
private def box29675_5_gram9_run0 : Option (Grid 12) := box29675_5_gram9_run0Rows.map Grid.ofRows
private theorem box29675_5_gram9_run0_eq : (box29675_5_gram8_left.bind (run row29675Orientation.signs 5 0xb485b185b89154819281)) = box29675_5_gram9_run0 := by decide +kernel

private theorem box29675_5_gram9_run : box29675_5_gram8_left.bind (run row29675Orientation.signs 5 0xb485b185b89154819281) = box29675_5_gram9_run0 :=
  box29675_5_gram9_run0_eq

private def box29675_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram9_run0 0 0 0 8 (91944236588365) false).map Grid.toRows)
private def box29675_5_gram9_left : Option (Grid 12) := box29675_5_gram9_leftRows.map Grid.ofRows
private theorem box29675_5_gram9_left_eq : splitChild? row29675Orientation.signs box29675_5_gram9_run0 0 0 0 8 (91944236588365) false = box29675_5_gram9_left := by decide +kernel

private def box29675_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram9_run0 0 0 0 8 (91944236588365) true).map Grid.toRows)
private def box29675_5_gram9_right : Option (Grid 12) := box29675_5_gram9_rightRows.map Grid.ofRows
private theorem box29675_5_gram9_right_eq : splitChild? row29675Orientation.signs box29675_5_gram9_run0 0 0 0 8 (91944236588365) true = box29675_5_gram9_right := by decide +kernel

private def box29675_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram9_left.bind (run row29675Orientation.signs 32 0x70b1b791b081b871b071b185b062b781b871b7a67680ba40b0946072b062907176806087718497a3735276808720731075847184978270823280874087208310))).map Grid.toRows)
private def box29675_5_gram10_run0 : Option (Grid 12) := box29675_5_gram10_run0Rows.map Grid.ofRows
private theorem box29675_5_gram10_run0_eq : (box29675_5_gram9_left.bind (run row29675Orientation.signs 32 0x70b1b791b081b871b071b185b062b781b871b7a67680ba40b0946072b062907176806087718497a3735276808720731075847184978270823280874087208310)) = box29675_5_gram10_run0 := by decide +kernel

private theorem box29675_5_gram10_run : box29675_5_gram9_left.bind (run row29675Orientation.signs 32 0x70b1b791b081b871b071b185b062b781b871b7a67680ba40b0946072b062907176806087718497a3735276808720731075847184978270823280874087208310) = box29675_5_gram10_run0 :=
  box29675_5_gram10_run0_eq

def box29675_5_gram10 : Tree 12 := .close 32 0x70b1b791b081b871b071b185b062b781b871b7a67680ba40b0946072b062907176806087718497a3735276808720731075847184978270823280874087208310
private theorem box29675_5_gram10_checked : box29675_5_gram10.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box29675_5_gram10_run (by decide +kernel)

private def box29675_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram9_right.bind (run row29675Orientation.signs 1 0x9081))).map Grid.toRows)
private def box29675_5_gram11_run0 : Option (Grid 12) := box29675_5_gram11_run0Rows.map Grid.ofRows
private theorem box29675_5_gram11_run0_eq : (box29675_5_gram9_right.bind (run row29675Orientation.signs 1 0x9081)) = box29675_5_gram11_run0 := by decide +kernel

private theorem box29675_5_gram11_run : box29675_5_gram9_right.bind (run row29675Orientation.signs 1 0x9081) = box29675_5_gram11_run0 :=
  box29675_5_gram11_run0_eq

private def box29675_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram11_run0 0 0 1 8 (-100805217387497) false).map Grid.toRows)
private def box29675_5_gram11_left : Option (Grid 12) := box29675_5_gram11_leftRows.map Grid.ofRows
private theorem box29675_5_gram11_left_eq : splitChild? row29675Orientation.signs box29675_5_gram11_run0 0 0 1 8 (-100805217387497) false = box29675_5_gram11_left := by decide +kernel

private def box29675_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram11_run0 0 0 1 8 (-100805217387497) true).map Grid.toRows)
private def box29675_5_gram11_right : Option (Grid 12) := box29675_5_gram11_rightRows.map Grid.ofRows
private theorem box29675_5_gram11_right_eq : splitChild? row29675Orientation.signs box29675_5_gram11_run0 0 0 1 8 (-100805217387497) true = box29675_5_gram11_right := by decide +kernel

private def box29675_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram11_left.bind (run row29675Orientation.signs 30 0xb075b0a47562b052b781a47087407540b7a67681b451504140314350ba40b185b09475847184658361836182b8915481438190815081b85187218310))).map Grid.toRows)
private def box29675_5_gram12_run0 : Option (Grid 12) := box29675_5_gram12_run0Rows.map Grid.ofRows
private theorem box29675_5_gram12_run0_eq : (box29675_5_gram11_left.bind (run row29675Orientation.signs 30 0xb075b0a47562b052b781a47087407540b7a67681b451504140314350ba40b185b09475847184658361836182b8915481438190815081b85187218310)) = box29675_5_gram12_run0 := by decide +kernel

private theorem box29675_5_gram12_run : box29675_5_gram11_left.bind (run row29675Orientation.signs 30 0xb075b0a47562b052b781a47087407540b7a67681b451504140314350ba40b185b09475847184658361836182b8915481438190815081b85187218310) = box29675_5_gram12_run0 :=
  box29675_5_gram12_run0_eq

def box29675_5_gram12 : Tree 12 := .close 30 0xb075b0a47562b052b781a47087407540b7a67681b451504140314350ba40b185b09475847184658361836182b8915481438190815081b85187218310
private theorem box29675_5_gram12_checked : box29675_5_gram12.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box29675_5_gram12_run (by decide +kernel)

private def box29675_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram11_right.bind (run row29675Orientation.signs 6 0xba40b0944350b48554815081))).map Grid.toRows)
private def box29675_5_gram13_run0 : Option (Grid 12) := box29675_5_gram13_run0Rows.map Grid.ofRows
private theorem box29675_5_gram13_run0_eq : (box29675_5_gram11_right.bind (run row29675Orientation.signs 6 0xba40b0944350b48554815081)) = box29675_5_gram13_run0 := by decide +kernel

private theorem box29675_5_gram13_run : box29675_5_gram11_right.bind (run row29675Orientation.signs 6 0xba40b0944350b48554815081) = box29675_5_gram13_run0 :=
  box29675_5_gram13_run0_eq

private def box29675_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram13_run0 0 0 0 8 (103350262787539) false).map Grid.toRows)
private def box29675_5_gram13_left : Option (Grid 12) := box29675_5_gram13_leftRows.map Grid.ofRows
private theorem box29675_5_gram13_left_eq : splitChild? row29675Orientation.signs box29675_5_gram13_run0 0 0 0 8 (103350262787539) false = box29675_5_gram13_left := by decide +kernel

private def box29675_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram13_run0 0 0 0 8 (103350262787539) true).map Grid.toRows)
private def box29675_5_gram13_right : Option (Grid 12) := box29675_5_gram13_rightRows.map Grid.ofRows
private theorem box29675_5_gram13_right_eq : splitChild? row29675Orientation.signs box29675_5_gram13_run0 0 0 0 8 (103350262787539) true = box29675_5_gram13_right := by decide +kernel

private def box29675_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram13_left.bind (run row29675Orientation.signs 20 0xb0a4b094b074b470b740b485b891b781b081b871b185b891b871b185b871b7a67184768087408720))).map Grid.toRows)
private def box29675_5_gram14_run0 : Option (Grid 12) := box29675_5_gram14_run0Rows.map Grid.ofRows
private theorem box29675_5_gram14_run0_eq : (box29675_5_gram13_left.bind (run row29675Orientation.signs 20 0xb0a4b094b074b470b740b485b891b781b081b871b185b891b871b185b871b7a67184768087408720)) = box29675_5_gram14_run0 := by decide +kernel

private theorem box29675_5_gram14_run : box29675_5_gram13_left.bind (run row29675Orientation.signs 20 0xb0a4b094b074b470b740b485b891b781b081b871b185b891b871b185b871b7a67184768087408720) = box29675_5_gram14_run0 :=
  box29675_5_gram14_run0_eq

def box29675_5_gram14 : Tree 12 := .close 20 0xb0a4b094b074b470b740b485b891b781b081b871b185b891b871b185b871b7a67184768087408720
private theorem box29675_5_gram14_checked : box29675_5_gram14.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box29675_5_gram14_run (by decide +kernel)

private def box29675_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram13_right.bind (run row29675Orientation.signs 23 0xb0a4b094b074b470b740b485b891b781b081b871b851b185b871b7a671847680a470ba40874040314381b0818310))).map Grid.toRows)
private def box29675_5_gram15_run0 : Option (Grid 12) := box29675_5_gram15_run0Rows.map Grid.ofRows
private theorem box29675_5_gram15_run0_eq : (box29675_5_gram13_right.bind (run row29675Orientation.signs 23 0xb0a4b094b074b470b740b485b891b781b081b871b851b185b871b7a671847680a470ba40874040314381b0818310)) = box29675_5_gram15_run0 := by decide +kernel

private theorem box29675_5_gram15_run : box29675_5_gram13_right.bind (run row29675Orientation.signs 23 0xb0a4b094b074b470b740b485b891b781b081b871b851b185b871b7a671847680a470ba40874040314381b0818310) = box29675_5_gram15_run0 :=
  box29675_5_gram15_run0_eq

def box29675_5_gram15 : Tree 12 := .close 23 0xb0a4b094b074b470b740b485b891b781b081b871b851b185b871b7a671847680a470ba40874040314381b0818310
private theorem box29675_5_gram15_checked : box29675_5_gram15.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box29675_5_gram15_run (by decide +kernel)

def box29675_5_gram13 : Tree 12 := .split 6 0xba40b0944350b48554815081 0 8 (103350262787539) box29675_5_gram14 box29675_5_gram15
private theorem box29675_5_gram13_checked : box29675_5_gram13.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box29675_5_gram13_run box29675_5_gram13_left_eq box29675_5_gram13_right_eq box29675_5_gram14_checked box29675_5_gram15_checked

def box29675_5_gram11 : Tree 12 := .split 1 0x9081 1 8 (-100805217387497) box29675_5_gram12 box29675_5_gram13
private theorem box29675_5_gram11_checked : box29675_5_gram11.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box29675_5_gram11_run box29675_5_gram11_left_eq box29675_5_gram11_right_eq box29675_5_gram12_checked box29675_5_gram13_checked

def box29675_5_gram9 : Tree 12 := .split 5 0xb485b185b89154819281 0 8 (91944236588365) box29675_5_gram10 box29675_5_gram11
private theorem box29675_5_gram9_checked : box29675_5_gram9.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box29675_5_gram9_run box29675_5_gram9_left_eq box29675_5_gram9_right_eq box29675_5_gram10_checked box29675_5_gram11_checked

private def box29675_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram8_right.bind (run row29675Orientation.signs 3 0x9541b4855481))).map Grid.toRows)
private def box29675_5_gram16_run0 : Option (Grid 12) := box29675_5_gram16_run0Rows.map Grid.ofRows
private theorem box29675_5_gram16_run0_eq : (box29675_5_gram8_right.bind (run row29675Orientation.signs 3 0x9541b4855481)) = box29675_5_gram16_run0 := by decide +kernel

private theorem box29675_5_gram16_run : box29675_5_gram8_right.bind (run row29675Orientation.signs 3 0x9541b4855481) = box29675_5_gram16_run0 :=
  box29675_5_gram16_run0_eq

private def box29675_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram16_run0 0 0 0 8 (91944236588365) false).map Grid.toRows)
private def box29675_5_gram16_left : Option (Grid 12) := box29675_5_gram16_leftRows.map Grid.ofRows
private theorem box29675_5_gram16_left_eq : splitChild? row29675Orientation.signs box29675_5_gram16_run0 0 0 0 8 (91944236588365) false = box29675_5_gram16_left := by decide +kernel

private def box29675_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram16_run0 0 0 0 8 (91944236588365) true).map Grid.toRows)
private def box29675_5_gram16_right : Option (Grid 12) := box29675_5_gram16_rightRows.map Grid.ofRows
private theorem box29675_5_gram16_right_eq : splitChild? row29675Orientation.signs box29675_5_gram16_run0 0 0 0 8 (91944236588365) true = box29675_5_gram16_right := by decide +kernel

private def box29675_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram16_left.bind (run row29675Orientation.signs 32 0xb75050b750a7b097a5b6b7a6ba8590a465b2b062b861b261762197a0a9809780a480a870a570a470a5b6a08690a4758465847184618497a3a893a09390838672607271626532a5215021a980a480648073806180ba40a84021308720762083203210b09864a7a18690a4a89370828672647261726072b06261327680a480a470a940a840874021303210428761876087a586217575847184a89390836182708240817680a28032807180a870874087208310))).map Grid.toRows)
private def box29675_5_gram17_run0 : Option (Grid 12) := box29675_5_gram17_run0Rows.map Grid.ofRows
private theorem box29675_5_gram17_run0_eq : (box29675_5_gram16_left.bind (run row29675Orientation.signs 32 0xb75050b750a7b097a5b6b7a6ba8590a465b2b062b861b261762197a0a9809780a480a870a570a470a5b6a08690a4758465847184618497a3a893a09390838672607271626532a5215021a980a480648073806180ba40a84021308720762083203210b09864a7a18690a4a89370828672647261726072b06261327680a480a470a940a840874021303210428761876087a586217575847184a89390836182708240817680a28032807180a870874087208310)) = box29675_5_gram17_run0 := by decide +kernel

private def box29675_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram17_run0.bind (run row29675Orientation.signs 32 0xb75050b750a7b097a5b6b7a6ba8590a465b2b062b861b261762197a0a9809780a480a870a570a470a5b6a08690a4758465847184618497a3a893a09390838672607271626532a5215021a980a480648073806180ba40a84021308720762083203210b09864a7a18690a4a893708286726472))).map Grid.toRows)
private def box29675_5_gram17_run32 : Option (Grid 12) := box29675_5_gram17_run32Rows.map Grid.ofRows
private theorem box29675_5_gram17_run32_eq : (box29675_5_gram17_run0.bind (run row29675Orientation.signs 32 0xb75050b750a7b097a5b6b7a6ba8590a465b2b062b861b261762197a0a9809780a480a870a570a470a5b6a08690a4758465847184618497a3a893a09390838672607271626532a5215021a980a480648073806180ba40a84021308720762083203210b09864a7a18690a4a893708286726472)) = box29675_5_gram17_run32 := by decide +kernel

private def box29675_5_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram17_run32.bind (run row29675Orientation.signs 25 0xb75050b750a7b097a5b6b7a6ba8590a465b2b062b861b261762197a0a9809780a480a870a570a470a5b6a08690a475846584))).map Grid.toRows)
private def box29675_5_gram17_run64 : Option (Grid 12) := box29675_5_gram17_run64Rows.map Grid.ofRows
private theorem box29675_5_gram17_run64_eq : (box29675_5_gram17_run32.bind (run row29675Orientation.signs 25 0xb75050b750a7b097a5b6b7a6ba8590a465b2b062b861b261762197a0a9809780a480a870a570a470a5b6a08690a475846584)) = box29675_5_gram17_run64 := by decide +kernel

private theorem box29675_5_gram17_run : box29675_5_gram16_left.bind (run row29675Orientation.signs 89 0xb75050b750a7b097a5b6b7a6ba8590a465b2b062b861b261762197a0a9809780a480a870a570a470a5b6a08690a4758465847184618497a3a893a09390838672607271626532a5215021a980a480648073806180ba40a84021308720762083203210b09864a7a18690a4a89370828672647261726072b06261327680a480a470a940a840874021303210428761876087a586217575847184a89390836182708240817680a28032807180a870874087208310) = box29675_5_gram17_run64 :=
  run_from_eq row29675Orientation.signs 32 57 0xb75050b750a7b097a5b6b7a6ba8590a465b2b062b861b261762197a0a9809780a480a870a570a470a5b6a08690a4758465847184618497a3a893a09390838672607271626532a5215021a980a480648073806180ba40a84021308720762083203210b09864a7a18690a4a89370828672647261726072b06261327680a480a470a940a840874021303210428761876087a586217575847184a89390836182708240817680a28032807180a870874087208310 box29675_5_gram17_run0_eq (run_from_eq row29675Orientation.signs 32 25 0xb75050b750a7b097a5b6b7a6ba8590a465b2b062b861b261762197a0a9809780a480a870a570a470a5b6a08690a4758465847184618497a3a893a09390838672607271626532a5215021a980a480648073806180ba40a84021308720762083203210b09864a7a18690a4a893708286726472 box29675_5_gram17_run32_eq (box29675_5_gram17_run64_eq))

def box29675_5_gram17 : Tree 12 := .close 89 0xb75050b750a7b097a5b6b7a6ba8590a465b2b062b861b261762197a0a9809780a480a870a570a470a5b6a08690a4758465847184618497a3a893a09390838672607271626532a5215021a980a480648073806180ba40a84021308720762083203210b09864a7a18690a4a89370828672647261726072b06261327680a480a470a940a840874021303210428761876087a586217575847184a89390836182708240817680a28032807180a870874087208310
private theorem box29675_5_gram17_checked : box29675_5_gram17.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box29675_5_gram17_run (by decide +kernel)

private theorem box29675_5_gram18_run : box29675_5_gram16_right.bind (run row29675Orientation.signs 0 0x0) = box29675_5_gram16_right :=
  run_from_zero row29675Orientation.signs 0 box29675_5_gram16_right

private def box29675_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram16_right 0 0 1 8 (-77427599344694) false).map Grid.toRows)
private def box29675_5_gram18_left : Option (Grid 12) := box29675_5_gram18_leftRows.map Grid.ofRows
private theorem box29675_5_gram18_left_eq : splitChild? row29675Orientation.signs box29675_5_gram16_right 0 0 1 8 (-77427599344694) false = box29675_5_gram18_left := by decide +kernel

private def box29675_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram16_right 0 0 1 8 (-77427599344694) true).map Grid.toRows)
private def box29675_5_gram18_right : Option (Grid 12) := box29675_5_gram18_rightRows.map Grid.ofRows
private theorem box29675_5_gram18_right_eq : splitChild? row29675Orientation.signs box29675_5_gram16_right 0 0 1 8 (-77427599344694) true = box29675_5_gram18_right := by decide +kernel

private def box29675_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram18_left.bind (run row29675Orientation.signs 4 0xb485b185b8915481))).map Grid.toRows)
private def box29675_5_gram19_run0 : Option (Grid 12) := box29675_5_gram19_run0Rows.map Grid.ofRows
private theorem box29675_5_gram19_run0_eq : (box29675_5_gram18_left.bind (run row29675Orientation.signs 4 0xb485b185b8915481)) = box29675_5_gram19_run0 := by decide +kernel

private theorem box29675_5_gram19_run : box29675_5_gram18_left.bind (run row29675Orientation.signs 4 0xb485b185b8915481) = box29675_5_gram19_run0 :=
  box29675_5_gram19_run0_eq

private def box29675_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram19_run0 0 0 0 8 (103350262787539) false).map Grid.toRows)
private def box29675_5_gram19_left : Option (Grid 12) := box29675_5_gram19_leftRows.map Grid.ofRows
private theorem box29675_5_gram19_left_eq : splitChild? row29675Orientation.signs box29675_5_gram19_run0 0 0 0 8 (103350262787539) false = box29675_5_gram19_left := by decide +kernel

private def box29675_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram19_run0 0 0 0 8 (103350262787539) true).map Grid.toRows)
private def box29675_5_gram19_right : Option (Grid 12) := box29675_5_gram19_rightRows.map Grid.ofRows
private theorem box29675_5_gram19_right_eq : splitChild? row29675Orientation.signs box29675_5_gram19_run0 0 0 0 8 (103350262787539) true = box29675_5_gram19_right := by decide +kernel

private def box29675_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram19_left.bind (run row29675Orientation.signs 8 0x80a7a8937082a870a940874040818310))).map Grid.toRows)
private def box29675_5_gram20_run0 : Option (Grid 12) := box29675_5_gram20_run0Rows.map Grid.ofRows
private theorem box29675_5_gram20_run0_eq : (box29675_5_gram19_left.bind (run row29675Orientation.signs 8 0x80a7a8937082a870a940874040818310)) = box29675_5_gram20_run0 := by decide +kernel

private theorem box29675_5_gram20_run : box29675_5_gram19_left.bind (run row29675Orientation.signs 8 0x80a7a8937082a870a940874040818310) = box29675_5_gram20_run0 :=
  box29675_5_gram20_run0_eq

def box29675_5_gram20 : Tree 12 := .close 8 0x80a7a8937082a870a940874040818310
private theorem box29675_5_gram20_checked : box29675_5_gram20.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box29675_5_gram20_run (by decide +kernel)

private def box29675_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram19_right.bind (run row29675Orientation.signs 8 0xb7a64350ba40b0949081508176808740))).map Grid.toRows)
private def box29675_5_gram21_run0 : Option (Grid 12) := box29675_5_gram21_run0Rows.map Grid.ofRows
private theorem box29675_5_gram21_run0_eq : (box29675_5_gram19_right.bind (run row29675Orientation.signs 8 0xb7a64350ba40b0949081508176808740)) = box29675_5_gram21_run0 := by decide +kernel

private theorem box29675_5_gram21_run : box29675_5_gram19_right.bind (run row29675Orientation.signs 8 0xb7a64350ba40b0949081508176808740) = box29675_5_gram21_run0 :=
  box29675_5_gram21_run0_eq

private def box29675_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram21_run0 0 0 1 8 (-83272003855395) false).map Grid.toRows)
private def box29675_5_gram21_left : Option (Grid 12) := box29675_5_gram21_leftRows.map Grid.ofRows
private theorem box29675_5_gram21_left_eq : splitChild? row29675Orientation.signs box29675_5_gram21_run0 0 0 1 8 (-83272003855395) false = box29675_5_gram21_left := by decide +kernel

private def box29675_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram21_run0 0 0 1 8 (-83272003855395) true).map Grid.toRows)
private def box29675_5_gram21_right : Option (Grid 12) := box29675_5_gram21_rightRows.map Grid.ofRows
private theorem box29675_5_gram21_right_eq : splitChild? row29675Orientation.signs box29675_5_gram21_run0 0 0 1 8 (-83272003855395) true = box29675_5_gram21_right := by decide +kernel

private def box29675_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram21_left.bind (run row29675Orientation.signs 32 0xb4a0b480ba40b82040bab2a5ba85b485a275b075b094b062b781b87175a0a8408740a54075406087a5b6b7a6b485b1857184a8937082657250417680a280a870a470ba40874040814031b09475846532b8919481548143819081508132808310))).map Grid.toRows)
private def box29675_5_gram22_run0 : Option (Grid 12) := box29675_5_gram22_run0Rows.map Grid.ofRows
private theorem box29675_5_gram22_run0_eq : (box29675_5_gram21_left.bind (run row29675Orientation.signs 32 0xb4a0b480ba40b82040bab2a5ba85b485a275b075b094b062b781b87175a0a8408740a54075406087a5b6b7a6b485b1857184a8937082657250417680a280a870a470ba40874040814031b09475846532b8919481548143819081508132808310)) = box29675_5_gram22_run0 := by decide +kernel

private def box29675_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram22_run0.bind (run row29675Orientation.signs 16 0xb4a0b480ba40b82040bab2a5ba85b485a275b075b094b062b781b87175a0a840))).map Grid.toRows)
private def box29675_5_gram22_run32 : Option (Grid 12) := box29675_5_gram22_run32Rows.map Grid.ofRows
private theorem box29675_5_gram22_run32_eq : (box29675_5_gram22_run0.bind (run row29675Orientation.signs 16 0xb4a0b480ba40b82040bab2a5ba85b485a275b075b094b062b781b87175a0a840)) = box29675_5_gram22_run32 := by decide +kernel

private theorem box29675_5_gram22_run : box29675_5_gram21_left.bind (run row29675Orientation.signs 48 0xb4a0b480ba40b82040bab2a5ba85b485a275b075b094b062b781b87175a0a8408740a54075406087a5b6b7a6b485b1857184a8937082657250417680a280a870a470ba40874040814031b09475846532b8919481548143819081508132808310) = box29675_5_gram22_run32 :=
  run_from_eq row29675Orientation.signs 32 16 0xb4a0b480ba40b82040bab2a5ba85b485a275b075b094b062b781b87175a0a8408740a54075406087a5b6b7a6b485b1857184a8937082657250417680a280a870a470ba40874040814031b09475846532b8919481548143819081508132808310 box29675_5_gram22_run0_eq (box29675_5_gram22_run32_eq)

def box29675_5_gram22 : Tree 12 := .close 48 0xb4a0b480ba40b82040bab2a5ba85b485a275b075b094b062b781b87175a0a8408740a54075406087a5b6b7a6b485b1857184a8937082657250417680a280a870a470ba40874040814031b09475846532b8919481548143819081508132808310
private theorem box29675_5_gram22_checked : box29675_5_gram22.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box29675_5_gram22_run (by decide +kernel)

private def box29675_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram21_right.bind (run row29675Orientation.signs 28 0xb075b0a4b0947584a083b7815081b7a087a0a870a470b450ba4087407140b895b485b09471845084a8939083958194815481508140818310))).map Grid.toRows)
private def box29675_5_gram23_run0 : Option (Grid 12) := box29675_5_gram23_run0Rows.map Grid.ofRows
private theorem box29675_5_gram23_run0_eq : (box29675_5_gram21_right.bind (run row29675Orientation.signs 28 0xb075b0a4b0947584a083b7815081b7a087a0a870a470b450ba4087407140b895b485b09471845084a8939083958194815481508140818310)) = box29675_5_gram23_run0 := by decide +kernel

private theorem box29675_5_gram23_run : box29675_5_gram21_right.bind (run row29675Orientation.signs 28 0xb075b0a4b0947584a083b7815081b7a087a0a870a470b450ba4087407140b895b485b09471845084a8939083958194815481508140818310) = box29675_5_gram23_run0 :=
  box29675_5_gram23_run0_eq

def box29675_5_gram23 : Tree 12 := .close 28 0xb075b0a4b0947584a083b7815081b7a087a0a870a470b450ba4087407140b895b485b09471845084a8939083958194815481508140818310
private theorem box29675_5_gram23_checked : box29675_5_gram23.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box29675_5_gram23_run (by decide +kernel)

def box29675_5_gram21 : Tree 12 := .split 8 0xb7a64350ba40b0949081508176808740 1 8 (-83272003855395) box29675_5_gram22 box29675_5_gram23
private theorem box29675_5_gram21_checked : box29675_5_gram21.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box29675_5_gram21_run box29675_5_gram21_left_eq box29675_5_gram21_right_eq box29675_5_gram22_checked box29675_5_gram23_checked

def box29675_5_gram19 : Tree 12 := .split 4 0xb485b185b8915481 0 8 (103350262787539) box29675_5_gram20 box29675_5_gram21
private theorem box29675_5_gram19_checked : box29675_5_gram19.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box29675_5_gram19_run box29675_5_gram19_left_eq box29675_5_gram19_right_eq box29675_5_gram20_checked box29675_5_gram21_checked

private def box29675_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram18_right.bind (run row29675Orientation.signs 32 0x97b5758497a387a075a07350b74050a8a5b6b4a673a5b4856472b870a470ba40a84065a864a7a5b6b7a6b485a485b0947584a09376a26572978187a075a0b870a470a840a54065a850a8a5b6b7a6b485a485a27590a47584a09376a2657287a075a0a480b870a470ba40a940a840a54065a8a5b6b7a6a27590a4b0947584a09376a2657287a075a0a480a470ba40a940a840a5b6a27590a4b0947584718497a3a09376a2657287a075a07680a480a470a940a840a5406087a5b6a27590a47584a093657287a07680a480a470a940a840a5406087a5b690a47584a093657287a07680a4807380a280a470ba40a940608790a4b0947584a09387a07680a4804280a940a8404287608790a4a8937082a870a470a9408740b48590a450846583908395815481508140818310))).map Grid.toRows)
private def box29675_5_gram24_run0 : Option (Grid 12) := box29675_5_gram24_run0Rows.map Grid.ofRows
private theorem box29675_5_gram24_run0_eq : (box29675_5_gram18_right.bind (run row29675Orientation.signs 32 0x97b5758497a387a075a07350b74050a8a5b6b4a673a5b4856472b870a470ba40a84065a864a7a5b6b7a6b485a485b0947584a09376a26572978187a075a0b870a470a840a54065a850a8a5b6b7a6b485a485a27590a47584a09376a2657287a075a0a480b870a470ba40a940a840a54065a8a5b6b7a6a27590a4b0947584a09376a2657287a075a0a480a470ba40a940a840a5b6a27590a4b0947584718497a3a09376a2657287a075a07680a480a470a940a840a5406087a5b6a27590a47584a093657287a07680a480a470a940a840a5406087a5b690a47584a093657287a07680a4807380a280a470ba40a940608790a4b0947584a09387a07680a4804280a940a8404287608790a4a8937082a870a470a9408740b48590a450846583908395815481508140818310)) = box29675_5_gram24_run0 := by decide +kernel

private def box29675_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram24_run0.bind (run row29675Orientation.signs 32 0x97b5758497a387a075a07350b74050a8a5b6b4a673a5b4856472b870a470ba40a84065a864a7a5b6b7a6b485a485b0947584a09376a26572978187a075a0b870a470a840a54065a850a8a5b6b7a6b485a485a27590a47584a09376a2657287a075a0a480b870a470ba40a940a840a54065a8a5b6b7a6a27590a4b0947584a09376a2657287a075a0a480a470ba40a940a840a5b6a27590a4b0947584718497a3a09376a2657287a075a07680a480a470a940a840a5406087a5b6a27590a47584a093657287a07680a480a470a940a840a5406087a5b690a47584a093657287a07680a4807380a280a470))).map Grid.toRows)
private def box29675_5_gram24_run32 : Option (Grid 12) := box29675_5_gram24_run32Rows.map Grid.ofRows
private theorem box29675_5_gram24_run32_eq : (box29675_5_gram24_run0.bind (run row29675Orientation.signs 32 0x97b5758497a387a075a07350b74050a8a5b6b4a673a5b4856472b870a470ba40a84065a864a7a5b6b7a6b485a485b0947584a09376a26572978187a075a0b870a470a840a54065a850a8a5b6b7a6b485a485a27590a47584a09376a2657287a075a0a480b870a470ba40a940a840a54065a8a5b6b7a6a27590a4b0947584a09376a2657287a075a0a480a470ba40a940a840a5b6a27590a4b0947584718497a3a09376a2657287a075a07680a480a470a940a840a5406087a5b6a27590a47584a093657287a07680a480a470a940a840a5406087a5b690a47584a093657287a07680a4807380a280a470)) = box29675_5_gram24_run32 := by decide +kernel

private def box29675_5_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram24_run32.bind (run row29675Orientation.signs 32 0x97b5758497a387a075a07350b74050a8a5b6b4a673a5b4856472b870a470ba40a84065a864a7a5b6b7a6b485a485b0947584a09376a26572978187a075a0b870a470a840a54065a850a8a5b6b7a6b485a485a27590a47584a09376a2657287a075a0a480b870a470ba40a940a840a54065a8a5b6b7a6a27590a4b0947584a09376a2657287a075a0a480a470ba40a940a840a5b6a27590a4b0947584718497a3a09376a2657287a075a0))).map Grid.toRows)
private def box29675_5_gram24_run64 : Option (Grid 12) := box29675_5_gram24_run64Rows.map Grid.ofRows
private theorem box29675_5_gram24_run64_eq : (box29675_5_gram24_run32.bind (run row29675Orientation.signs 32 0x97b5758497a387a075a07350b74050a8a5b6b4a673a5b4856472b870a470ba40a84065a864a7a5b6b7a6b485a485b0947584a09376a26572978187a075a0b870a470a840a54065a850a8a5b6b7a6b485a485a27590a47584a09376a2657287a075a0a480b870a470ba40a940a840a54065a8a5b6b7a6a27590a4b0947584a09376a2657287a075a0a480a470ba40a940a840a5b6a27590a4b0947584718497a3a09376a2657287a075a0)) = box29675_5_gram24_run64 := by decide +kernel

private def box29675_5_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram24_run64.bind (run row29675Orientation.signs 32 0x97b5758497a387a075a07350b74050a8a5b6b4a673a5b4856472b870a470ba40a84065a864a7a5b6b7a6b485a485b0947584a09376a26572978187a075a0b870a470a840a54065a850a8a5b6b7a6b485a485a27590a47584a09376a2657287a075a0a480b870a470ba40))).map Grid.toRows)
private def box29675_5_gram24_run96 : Option (Grid 12) := box29675_5_gram24_run96Rows.map Grid.ofRows
private theorem box29675_5_gram24_run96_eq : (box29675_5_gram24_run64.bind (run row29675Orientation.signs 32 0x97b5758497a387a075a07350b74050a8a5b6b4a673a5b4856472b870a470ba40a84065a864a7a5b6b7a6b485a485b0947584a09376a26572978187a075a0b870a470a840a54065a850a8a5b6b7a6b485a485a27590a47584a09376a2657287a075a0a480b870a470ba40)) = box29675_5_gram24_run96 := by decide +kernel

private def box29675_5_gram24_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram24_run96.bind (run row29675Orientation.signs 21 0x97b5758497a387a075a07350b74050a8a5b6b4a673a5b4856472b870a470ba40a84065a864a7a5b6b7a6))).map Grid.toRows)
private def box29675_5_gram24_run128 : Option (Grid 12) := box29675_5_gram24_run128Rows.map Grid.ofRows
private theorem box29675_5_gram24_run128_eq : (box29675_5_gram24_run96.bind (run row29675Orientation.signs 21 0x97b5758497a387a075a07350b74050a8a5b6b4a673a5b4856472b870a470ba40a84065a864a7a5b6b7a6)) = box29675_5_gram24_run128 := by decide +kernel

private theorem box29675_5_gram24_run : box29675_5_gram18_right.bind (run row29675Orientation.signs 149 0x97b5758497a387a075a07350b74050a8a5b6b4a673a5b4856472b870a470ba40a84065a864a7a5b6b7a6b485a485b0947584a09376a26572978187a075a0b870a470a840a54065a850a8a5b6b7a6b485a485a27590a47584a09376a2657287a075a0a480b870a470ba40a940a840a54065a8a5b6b7a6a27590a4b0947584a09376a2657287a075a0a480a470ba40a940a840a5b6a27590a4b0947584718497a3a09376a2657287a075a07680a480a470a940a840a5406087a5b6a27590a47584a093657287a07680a480a470a940a840a5406087a5b690a47584a093657287a07680a4807380a280a470ba40a940608790a4b0947584a09387a07680a4804280a940a8404287608790a4a8937082a870a470a9408740b48590a450846583908395815481508140818310) = box29675_5_gram24_run128 :=
  run_from_eq row29675Orientation.signs 32 117 0x97b5758497a387a075a07350b74050a8a5b6b4a673a5b4856472b870a470ba40a84065a864a7a5b6b7a6b485a485b0947584a09376a26572978187a075a0b870a470a840a54065a850a8a5b6b7a6b485a485a27590a47584a09376a2657287a075a0a480b870a470ba40a940a840a54065a8a5b6b7a6a27590a4b0947584a09376a2657287a075a0a480a470ba40a940a840a5b6a27590a4b0947584718497a3a09376a2657287a075a07680a480a470a940a840a5406087a5b6a27590a47584a093657287a07680a480a470a940a840a5406087a5b690a47584a093657287a07680a4807380a280a470ba40a940608790a4b0947584a09387a07680a4804280a940a8404287608790a4a8937082a870a470a9408740b48590a450846583908395815481508140818310 box29675_5_gram24_run0_eq (run_from_eq row29675Orientation.signs 32 85 0x97b5758497a387a075a07350b74050a8a5b6b4a673a5b4856472b870a470ba40a84065a864a7a5b6b7a6b485a485b0947584a09376a26572978187a075a0b870a470a840a54065a850a8a5b6b7a6b485a485a27590a47584a09376a2657287a075a0a480b870a470ba40a940a840a54065a8a5b6b7a6a27590a4b0947584a09376a2657287a075a0a480a470ba40a940a840a5b6a27590a4b0947584718497a3a09376a2657287a075a07680a480a470a940a840a5406087a5b6a27590a47584a093657287a07680a480a470a940a840a5406087a5b690a47584a093657287a07680a4807380a280a470 box29675_5_gram24_run32_eq (run_from_eq row29675Orientation.signs 32 53 0x97b5758497a387a075a07350b74050a8a5b6b4a673a5b4856472b870a470ba40a84065a864a7a5b6b7a6b485a485b0947584a09376a26572978187a075a0b870a470a840a54065a850a8a5b6b7a6b485a485a27590a47584a09376a2657287a075a0a480b870a470ba40a940a840a54065a8a5b6b7a6a27590a4b0947584a09376a2657287a075a0a480a470ba40a940a840a5b6a27590a4b0947584718497a3a09376a2657287a075a0 box29675_5_gram24_run64_eq (run_from_eq row29675Orientation.signs 32 21 0x97b5758497a387a075a07350b74050a8a5b6b4a673a5b4856472b870a470ba40a84065a864a7a5b6b7a6b485a485b0947584a09376a26572978187a075a0b870a470a840a54065a850a8a5b6b7a6b485a485a27590a47584a09376a2657287a075a0a480b870a470ba40 box29675_5_gram24_run96_eq (box29675_5_gram24_run128_eq))))

def box29675_5_gram24 : Tree 12 := .close 149 0x97b5758497a387a075a07350b74050a8a5b6b4a673a5b4856472b870a470ba40a84065a864a7a5b6b7a6b485a485b0947584a09376a26572978187a075a0b870a470a840a54065a850a8a5b6b7a6b485a485a27590a47584a09376a2657287a075a0a480b870a470ba40a940a840a54065a8a5b6b7a6a27590a4b0947584a09376a2657287a075a0a480a470ba40a940a840a5b6a27590a4b0947584718497a3a09376a2657287a075a07680a480a470a940a840a5406087a5b6a27590a47584a093657287a07680a480a470a940a840a5406087a5b690a47584a093657287a07680a4807380a280a470ba40a940608790a4b0947584a09387a07680a4804280a940a8404287608790a4a8937082a870a470a9408740b48590a450846583908395815481508140818310
private theorem box29675_5_gram24_checked : box29675_5_gram24.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box29675_5_gram24_run (by decide +kernel)

def box29675_5_gram18 : Tree 12 := .split 0 0x0 1 8 (-77427599344694) box29675_5_gram19 box29675_5_gram24
private theorem box29675_5_gram18_checked : box29675_5_gram18.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box29675_5_gram18_run box29675_5_gram18_left_eq box29675_5_gram18_right_eq box29675_5_gram19_checked box29675_5_gram24_checked

def box29675_5_gram16 : Tree 12 := .split 3 0x9541b4855481 0 8 (91944236588365) box29675_5_gram17 box29675_5_gram18
private theorem box29675_5_gram16_checked : box29675_5_gram16.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box29675_5_gram16_run box29675_5_gram16_left_eq box29675_5_gram16_right_eq box29675_5_gram17_checked box29675_5_gram18_checked

def box29675_5_gram8 : Tree 12 := .split 2 0xa8748740 1 8 (-89116408366095) box29675_5_gram9 box29675_5_gram16
private theorem box29675_5_gram8_checked : box29675_5_gram8.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box29675_5_gram8_run box29675_5_gram8_left_eq box29675_5_gram8_right_eq box29675_5_gram9_checked box29675_5_gram16_checked

def box29675_5_gram6 : Tree 12 := .split 2 0xb185b891 0 8 (69132184190016) box29675_5_gram7 box29675_5_gram8
private theorem box29675_5_gram6_checked : box29675_5_gram6.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box29675_5_gram6_run box29675_5_gram6_left_eq box29675_5_gram6_right_eq box29675_5_gram7_checked box29675_5_gram8_checked

private def box29675_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram5_right.bind (run row29675Orientation.signs 19 0xb895718481545481872081545481815495815481815454818154548181545481954181545481))).map Grid.toRows)
private def box29675_5_gram25_run0 : Option (Grid 12) := box29675_5_gram25_run0Rows.map Grid.ofRows
private theorem box29675_5_gram25_run0_eq : (box29675_5_gram5_right.bind (run row29675Orientation.signs 19 0xb895718481545481872081545481815495815481815454818154548181545481954181545481)) = box29675_5_gram25_run0 := by decide +kernel

private theorem box29675_5_gram25_run : box29675_5_gram5_right.bind (run row29675Orientation.signs 19 0xb895718481545481872081545481815495815481815454818154548181545481954181545481) = box29675_5_gram25_run0 :=
  box29675_5_gram25_run0_eq

private def box29675_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram25_run0 0 0 0 8 (70884008946096) false).map Grid.toRows)
private def box29675_5_gram25_left : Option (Grid 12) := box29675_5_gram25_leftRows.map Grid.ofRows
private theorem box29675_5_gram25_left_eq : splitChild? row29675Orientation.signs box29675_5_gram25_run0 0 0 0 8 (70884008946096) false = box29675_5_gram25_left := by decide +kernel

private def box29675_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram25_run0 0 0 0 8 (70884008946096) true).map Grid.toRows)
private def box29675_5_gram25_right : Option (Grid 12) := box29675_5_gram25_rightRows.map Grid.ofRows
private theorem box29675_5_gram25_right_eq : splitChild? row29675Orientation.signs box29675_5_gram25_run0 0 0 0 8 (70884008946096) true = box29675_5_gram25_right := by decide +kernel

private def box29675_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram25_left.bind (run row29675Orientation.signs 5 0x80728741718087408720))).map Grid.toRows)
private def box29675_5_gram26_run0 : Option (Grid 12) := box29675_5_gram26_run0Rows.map Grid.ofRows
private theorem box29675_5_gram26_run0_eq : (box29675_5_gram25_left.bind (run row29675Orientation.signs 5 0x80728741718087408720)) = box29675_5_gram26_run0 := by decide +kernel

private theorem box29675_5_gram26_run : box29675_5_gram25_left.bind (run row29675Orientation.signs 5 0x80728741718087408720) = box29675_5_gram26_run0 :=
  box29675_5_gram26_run0_eq

def box29675_5_gram26 : Tree 12 := .close 5 0x80728741718087408720
private theorem box29675_5_gram26_checked : box29675_5_gram26.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box29675_5_gram26_run (by decide +kernel)

private def box29675_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram25_right.bind (run row29675Orientation.signs 32 0x52b6b2757584b740b7a6b485b0a4b094b7814051872150217680b870a470ba40874021303210b7a6b895b485b18590a4b09471848154b891b7819581948154814051872150217680a470ba40a9408740213032106087b895b485b18590a4b0947184b754815470826572b052b891958194815481508140817680a470874075402130b895b48590a4758450848154b891958194815481508140813280872083103210))).map Grid.toRows)
private def box29675_5_gram27_run0 : Option (Grid 12) := box29675_5_gram27_run0Rows.map Grid.ofRows
private theorem box29675_5_gram27_run0_eq : (box29675_5_gram25_right.bind (run row29675Orientation.signs 32 0x52b6b2757584b740b7a6b485b0a4b094b7814051872150217680b870a470ba40874021303210b7a6b895b485b18590a4b09471848154b891b7819581948154814051872150217680a470ba40a9408740213032106087b895b485b18590a4b0947184b754815470826572b052b891958194815481508140817680a470874075402130b895b48590a4758450848154b891958194815481508140813280872083103210)) = box29675_5_gram27_run0 := by decide +kernel

private def box29675_5_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram27_run0.bind (run row29675Orientation.signs 32 0x52b6b2757584b740b7a6b485b0a4b094b7814051872150217680b870a470ba40874021303210b7a6b895b485b18590a4b09471848154b891b7819581948154814051872150217680a470ba40a9408740213032106087b895b485b18590a4b0947184))).map Grid.toRows)
private def box29675_5_gram27_run32 : Option (Grid 12) := box29675_5_gram27_run32Rows.map Grid.ofRows
private theorem box29675_5_gram27_run32_eq : (box29675_5_gram27_run0.bind (run row29675Orientation.signs 32 0x52b6b2757584b740b7a6b485b0a4b094b7814051872150217680b870a470ba40874021303210b7a6b895b485b18590a4b09471848154b891b7819581948154814051872150217680a470ba40a9408740213032106087b895b485b18590a4b0947184)) = box29675_5_gram27_run32 := by decide +kernel

private def box29675_5_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram27_run32.bind (run row29675Orientation.signs 17 0x52b6b2757584b740b7a6b485b0a4b094b7814051872150217680b870a470ba408740))).map Grid.toRows)
private def box29675_5_gram27_run64 : Option (Grid 12) := box29675_5_gram27_run64Rows.map Grid.ofRows
private theorem box29675_5_gram27_run64_eq : (box29675_5_gram27_run32.bind (run row29675Orientation.signs 17 0x52b6b2757584b740b7a6b485b0a4b094b7814051872150217680b870a470ba408740)) = box29675_5_gram27_run64 := by decide +kernel

private theorem box29675_5_gram27_run : box29675_5_gram25_right.bind (run row29675Orientation.signs 81 0x52b6b2757584b740b7a6b485b0a4b094b7814051872150217680b870a470ba40874021303210b7a6b895b485b18590a4b09471848154b891b7819581948154814051872150217680a470ba40a9408740213032106087b895b485b18590a4b0947184b754815470826572b052b891958194815481508140817680a470874075402130b895b48590a4758450848154b891958194815481508140813280872083103210) = box29675_5_gram27_run64 :=
  run_from_eq row29675Orientation.signs 32 49 0x52b6b2757584b740b7a6b485b0a4b094b7814051872150217680b870a470ba40874021303210b7a6b895b485b18590a4b09471848154b891b7819581948154814051872150217680a470ba40a9408740213032106087b895b485b18590a4b0947184b754815470826572b052b891958194815481508140817680a470874075402130b895b48590a4758450848154b891958194815481508140813280872083103210 box29675_5_gram27_run0_eq (run_from_eq row29675Orientation.signs 32 17 0x52b6b2757584b740b7a6b485b0a4b094b7814051872150217680b870a470ba40874021303210b7a6b895b485b18590a4b09471848154b891b7819581948154814051872150217680a470ba40a9408740213032106087b895b485b18590a4b0947184 box29675_5_gram27_run32_eq (box29675_5_gram27_run64_eq))

def box29675_5_gram27 : Tree 12 := .close 81 0x52b6b2757584b740b7a6b485b0a4b094b7814051872150217680b870a470ba40874021303210b7a6b895b485b18590a4b09471848154b891b7819581948154814051872150217680a470ba40a9408740213032106087b895b485b18590a4b0947184b754815470826572b052b891958194815481508140817680a470874075402130b895b48590a4758450848154b891958194815481508140813280872083103210
private theorem box29675_5_gram27_checked : box29675_5_gram27.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box29675_5_gram27_run (by decide +kernel)

def box29675_5_gram25 : Tree 12 := .split 19 0xb895718481545481872081545481815495815481815454818154548181545481954181545481 0 8 (70884008946096) box29675_5_gram26 box29675_5_gram27
private theorem box29675_5_gram25_checked : box29675_5_gram25.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box29675_5_gram25_run box29675_5_gram25_left_eq box29675_5_gram25_right_eq box29675_5_gram26_checked box29675_5_gram27_checked

def box29675_5_gram5 : Tree 12 := .split 1 0x6082 1 8 (-65738790323292) box29675_5_gram6 box29675_5_gram25
theorem box29675_5_gram5_checked : box29675_5_gram5.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box29675_5_gram5_run box29675_5_gram5_left_eq box29675_5_gram5_right_eq box29675_5_gram6_checked box29675_5_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
