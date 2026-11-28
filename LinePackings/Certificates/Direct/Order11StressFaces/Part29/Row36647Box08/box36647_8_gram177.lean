module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_8_gram177_run : box36647_8_gram145_right.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram145_right :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram145_right

private def box36647_8_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram145_right 0 0 4 6 (-172840822932960) false).map Grid.toRows)
private def box36647_8_gram177_left : Option (Grid 11) := box36647_8_gram177_leftRows.map Grid.ofRows
private theorem box36647_8_gram177_left_eq : splitChild? row36647Orientation.signs box36647_8_gram145_right 0 0 4 6 (-172840822932960) false = box36647_8_gram177_left := by decide +kernel

private def box36647_8_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram145_right 0 0 4 6 (-172840822932960) true).map Grid.toRows)
private def box36647_8_gram177_right : Option (Grid 11) := box36647_8_gram177_rightRows.map Grid.ofRows
private theorem box36647_8_gram177_right_eq : splitChild? row36647Orientation.signs box36647_8_gram145_right 0 0 4 6 (-172840822932960) true = box36647_8_gram177_right := by decide +kernel

private def box36647_8_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram177_left.bind (run row36647Orientation.signs 3 0x9864a4968694))).map Grid.toRows)
private def box36647_8_gram178_run0 : Option (Grid 11) := box36647_8_gram178_run0Rows.map Grid.ofRows
private theorem box36647_8_gram178_run0_eq : (box36647_8_gram177_left.bind (run row36647Orientation.signs 3 0x9864a4968694)) = box36647_8_gram178_run0 := by decide +kernel

private theorem box36647_8_gram178_run : box36647_8_gram177_left.bind (run row36647Orientation.signs 3 0x9864a4968694) = box36647_8_gram178_run0 :=
  box36647_8_gram178_run0_eq

private def box36647_8_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram178_run0 0 0 5 6 (122349429750258) false).map Grid.toRows)
private def box36647_8_gram178_left : Option (Grid 11) := box36647_8_gram178_leftRows.map Grid.ofRows
private theorem box36647_8_gram178_left_eq : splitChild? row36647Orientation.signs box36647_8_gram178_run0 0 0 5 6 (122349429750258) false = box36647_8_gram178_left := by decide +kernel

private def box36647_8_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram178_run0 0 0 5 6 (122349429750258) true).map Grid.toRows)
private def box36647_8_gram178_right : Option (Grid 11) := box36647_8_gram178_rightRows.map Grid.ofRows
private theorem box36647_8_gram178_right_eq : splitChild? row36647Orientation.signs box36647_8_gram178_run0 0 0 5 6 (122349429750258) true = box36647_8_gram178_right := by decide +kernel

private def box36647_8_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram178_left.bind (run row36647Orientation.signs 8 0x2165615221a66194915442a6a465a2659564))).map Grid.toRows)
private def box36647_8_gram179_run0 : Option (Grid 11) := box36647_8_gram179_run0Rows.map Grid.ofRows
private theorem box36647_8_gram179_run0_eq : (box36647_8_gram178_left.bind (run row36647Orientation.signs 8 0x2165615221a66194915442a6a465a2659564)) = box36647_8_gram179_run0 := by decide +kernel

private def box36647_8_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram179_run0.bind (run row36647Orientation.signs 1 0x2165))).map Grid.toRows)
private def box36647_8_gram179_run8 : Option (Grid 11) := box36647_8_gram179_run8Rows.map Grid.ofRows
private theorem box36647_8_gram179_run8_eq : (box36647_8_gram179_run0.bind (run row36647Orientation.signs 1 0x2165)) = box36647_8_gram179_run8 := by decide +kernel

private theorem box36647_8_gram179_run : box36647_8_gram178_left.bind (run row36647Orientation.signs 9 0x2165615221a66194915442a6a465a2659564) = box36647_8_gram179_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x2165615221a66194915442a6a465a2659564 box36647_8_gram179_run0_eq (box36647_8_gram179_run8_eq)

private def box36647_8_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram179_run8 0 0 4 5 (33989491680531) false).map Grid.toRows)
private def box36647_8_gram179_left : Option (Grid 11) := box36647_8_gram179_leftRows.map Grid.ofRows
private theorem box36647_8_gram179_left_eq : splitChild? row36647Orientation.signs box36647_8_gram179_run8 0 0 4 5 (33989491680531) false = box36647_8_gram179_left := by decide +kernel

private def box36647_8_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram179_run8 0 0 4 5 (33989491680531) true).map Grid.toRows)
private def box36647_8_gram179_right : Option (Grid 11) := box36647_8_gram179_rightRows.map Grid.ofRows
private theorem box36647_8_gram179_right_eq : splitChild? row36647Orientation.signs box36647_8_gram179_run8 0 0 4 5 (33989491680531) true = box36647_8_gram179_right := by decide +kernel

private def box36647_8_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram179_left.bind (run row36647Orientation.signs 8 0x85a68654321085a686543120321085a686546052506185a686a4615440515021312043a8a4656194915421544251))).map Grid.toRows)
private def box36647_8_gram180_run0 : Option (Grid 11) := box36647_8_gram180_run0Rows.map Grid.ofRows
private theorem box36647_8_gram180_run0_eq : (box36647_8_gram179_left.bind (run row36647Orientation.signs 8 0x85a68654321085a686543120321085a686546052506185a686a4615440515021312043a8a4656194915421544251)) = box36647_8_gram180_run0 := by decide +kernel

private def box36647_8_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram180_run0.bind (run row36647Orientation.signs 8 0x85a68654321085a686543120321085a686546052506185a686a461544051))).map Grid.toRows)
private def box36647_8_gram180_run8 : Option (Grid 11) := box36647_8_gram180_run8Rows.map Grid.ofRows
private theorem box36647_8_gram180_run8_eq : (box36647_8_gram180_run0.bind (run row36647Orientation.signs 8 0x85a68654321085a686543120321085a686546052506185a686a461544051)) = box36647_8_gram180_run8 := by decide +kernel

private def box36647_8_gram180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram180_run8.bind (run row36647Orientation.signs 7 0x85a68654321085a6865431203210))).map Grid.toRows)
private def box36647_8_gram180_run16 : Option (Grid 11) := box36647_8_gram180_run16Rows.map Grid.ofRows
private theorem box36647_8_gram180_run16_eq : (box36647_8_gram180_run8.bind (run row36647Orientation.signs 7 0x85a68654321085a6865431203210)) = box36647_8_gram180_run16 := by decide +kernel

private theorem box36647_8_gram180_run : box36647_8_gram179_left.bind (run row36647Orientation.signs 23 0x85a68654321085a686543120321085a686546052506185a686a4615440515021312043a8a4656194915421544251) = box36647_8_gram180_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x85a68654321085a686543120321085a686546052506185a686a4615440515021312043a8a4656194915421544251 box36647_8_gram180_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x85a68654321085a686543120321085a686546052506185a686a461544051 box36647_8_gram180_run8_eq (box36647_8_gram180_run16_eq))

private def box36647_8_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram180_run16 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram180_left : Option (Grid 11) := box36647_8_gram180_leftRows.map Grid.ofRows
private theorem box36647_8_gram180_left_eq : splitChild? row36647Orientation.signs box36647_8_gram180_run16 0 0 4 6 (-185463671228635) false = box36647_8_gram180_left := by decide +kernel

private def box36647_8_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram180_run16 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram180_right : Option (Grid 11) := box36647_8_gram180_rightRows.map Grid.ofRows
private theorem box36647_8_gram180_right_eq : splitChild? row36647Orientation.signs box36647_8_gram180_run16 0 0 4 6 (-185463671228635) true = box36647_8_gram180_right := by decide +kernel

private def box36647_8_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram180_left.bind (run row36647Orientation.signs 8 0x5398859753979587937598648654935487535342539793854385539785a6986486549382821085a698648654825480544051502185a6819485648654925491542154804185a692a682a642a681a6a4658694a96495648654))).map Grid.toRows)
private def box36647_8_gram181_run0 : Option (Grid 11) := box36647_8_gram181_run0Rows.map Grid.ofRows
private theorem box36647_8_gram181_run0_eq : (box36647_8_gram180_left.bind (run row36647Orientation.signs 8 0x5398859753979587937598648654935487535342539793854385539785a6986486549382821085a698648654825480544051502185a6819485648654925491542154804185a692a682a642a681a6a4658694a96495648654)) = box36647_8_gram181_run0 := by decide +kernel

private def box36647_8_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram181_run0.bind (run row36647Orientation.signs 8 0x5398859753979587937598648654935487535342539793854385539785a6986486549382821085a698648654825480544051502185a6819485648654925491542154804185a692a6))).map Grid.toRows)
private def box36647_8_gram181_run8 : Option (Grid 11) := box36647_8_gram181_run8Rows.map Grid.ofRows
private theorem box36647_8_gram181_run8_eq : (box36647_8_gram181_run0.bind (run row36647Orientation.signs 8 0x5398859753979587937598648654935487535342539793854385539785a6986486549382821085a698648654825480544051502185a6819485648654925491542154804185a692a6)) = box36647_8_gram181_run8 := by decide +kernel

private def box36647_8_gram181_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram181_run8.bind (run row36647Orientation.signs 8 0x5398859753979587937598648654935487535342539793854385539785a6986486549382821085a698648654825480544051502185a68194))).map Grid.toRows)
private def box36647_8_gram181_run16 : Option (Grid 11) := box36647_8_gram181_run16Rows.map Grid.ofRows
private theorem box36647_8_gram181_run16_eq : (box36647_8_gram181_run8.bind (run row36647Orientation.signs 8 0x5398859753979587937598648654935487535342539793854385539785a6986486549382821085a698648654825480544051502185a68194)) = box36647_8_gram181_run16 := by decide +kernel

private def box36647_8_gram181_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram181_run16.bind (run row36647Orientation.signs 8 0x5398859753979587937598648654935487535342539793854385539785a6986486549382821085a6))).map Grid.toRows)
private def box36647_8_gram181_run24 : Option (Grid 11) := box36647_8_gram181_run24Rows.map Grid.ofRows
private theorem box36647_8_gram181_run24_eq : (box36647_8_gram181_run16.bind (run row36647Orientation.signs 8 0x5398859753979587937598648654935487535342539793854385539785a6986486549382821085a6)) = box36647_8_gram181_run24 := by decide +kernel

private def box36647_8_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram181_run24.bind (run row36647Orientation.signs 8 0x539885975397958793759864865493548753534253979385))).map Grid.toRows)
private def box36647_8_gram181_run32 : Option (Grid 11) := box36647_8_gram181_run32Rows.map Grid.ofRows
private theorem box36647_8_gram181_run32_eq : (box36647_8_gram181_run24.bind (run row36647Orientation.signs 8 0x539885975397958793759864865493548753534253979385)) = box36647_8_gram181_run32 := by decide +kernel

private def box36647_8_gram181_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram181_run32.bind (run row36647Orientation.signs 4 0x5398859753979587))).map Grid.toRows)
private def box36647_8_gram181_run40 : Option (Grid 11) := box36647_8_gram181_run40Rows.map Grid.ofRows
private theorem box36647_8_gram181_run40_eq : (box36647_8_gram181_run32.bind (run row36647Orientation.signs 4 0x5398859753979587)) = box36647_8_gram181_run40 := by decide +kernel

private theorem box36647_8_gram181_run : box36647_8_gram180_left.bind (run row36647Orientation.signs 44 0x5398859753979587937598648654935487535342539793854385539785a6986486549382821085a698648654825480544051502185a6819485648654925491542154804185a692a682a642a681a6a4658694a96495648654) = box36647_8_gram181_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x5398859753979587937598648654935487535342539793854385539785a6986486549382821085a698648654825480544051502185a6819485648654925491542154804185a692a682a642a681a6a4658694a96495648654 box36647_8_gram181_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x5398859753979587937598648654935487535342539793854385539785a6986486549382821085a698648654825480544051502185a6819485648654925491542154804185a692a6 box36647_8_gram181_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x5398859753979587937598648654935487535342539793854385539785a6986486549382821085a698648654825480544051502185a68194 box36647_8_gram181_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x5398859753979587937598648654935487535342539793854385539785a6986486549382821085a6 box36647_8_gram181_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x539885975397958793759864865493548753534253979385 box36647_8_gram181_run32_eq (box36647_8_gram181_run40_eq)))))

def box36647_8_gram181 : Tree 11 := .close 44 0x5398859753979587937598648654935487535342539793854385539785a6986486549382821085a698648654825480544051502185a6819485648654925491542154804185a692a682a642a681a6a4658694a96495648654
private theorem box36647_8_gram181_checked : box36647_8_gram181.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram180_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram181_run (by decide +kernel)

private def box36647_8_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram180_right.bind (run row36647Orientation.signs 8 0x4297928686a572547283827374928742854274518230712085a682a63274986486547254715470837492438287428061821085a682a6865492547254805460528061506140518041502185a642a681a67495a165216581949564916486546154))).map Grid.toRows)
private def box36647_8_gram182_run0 : Option (Grid 11) := box36647_8_gram182_run0Rows.map Grid.ofRows
private theorem box36647_8_gram182_run0_eq : (box36647_8_gram180_right.bind (run row36647Orientation.signs 8 0x4297928686a572547283827374928742854274518230712085a682a63274986486547254715470837492438287428061821085a682a6865492547254805460528061506140518041502185a642a681a67495a165216581949564916486546154)) = box36647_8_gram182_run0 := by decide +kernel

private def box36647_8_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram182_run0.bind (run row36647Orientation.signs 8 0x4297928686a572547283827374928742854274518230712085a682a63274986486547254715470837492438287428061821085a682a6865492547254805460528061506140518041502185a642a681a6))).map Grid.toRows)
private def box36647_8_gram182_run8 : Option (Grid 11) := box36647_8_gram182_run8Rows.map Grid.ofRows
private theorem box36647_8_gram182_run8_eq : (box36647_8_gram182_run0.bind (run row36647Orientation.signs 8 0x4297928686a572547283827374928742854274518230712085a682a63274986486547254715470837492438287428061821085a682a6865492547254805460528061506140518041502185a642a681a6)) = box36647_8_gram182_run8 := by decide +kernel

private def box36647_8_gram182_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram182_run8.bind (run row36647Orientation.signs 8 0x4297928686a572547283827374928742854274518230712085a682a63274986486547254715470837492438287428061821085a682a686549254725480546052))).map Grid.toRows)
private def box36647_8_gram182_run16 : Option (Grid 11) := box36647_8_gram182_run16Rows.map Grid.ofRows
private theorem box36647_8_gram182_run16_eq : (box36647_8_gram182_run8.bind (run row36647Orientation.signs 8 0x4297928686a572547283827374928742854274518230712085a682a63274986486547254715470837492438287428061821085a682a686549254725480546052)) = box36647_8_gram182_run16 := by decide +kernel

private def box36647_8_gram182_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram182_run16.bind (run row36647Orientation.signs 8 0x4297928686a572547283827374928742854274518230712085a682a63274986486547254715470837492438287428061))).map Grid.toRows)
private def box36647_8_gram182_run24 : Option (Grid 11) := box36647_8_gram182_run24Rows.map Grid.ofRows
private theorem box36647_8_gram182_run24_eq : (box36647_8_gram182_run16.bind (run row36647Orientation.signs 8 0x4297928686a572547283827374928742854274518230712085a682a63274986486547254715470837492438287428061)) = box36647_8_gram182_run24 := by decide +kernel

private def box36647_8_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram182_run24.bind (run row36647Orientation.signs 8 0x4297928686a572547283827374928742854274518230712085a682a632749864))).map Grid.toRows)
private def box36647_8_gram182_run32 : Option (Grid 11) := box36647_8_gram182_run32Rows.map Grid.ofRows
private theorem box36647_8_gram182_run32_eq : (box36647_8_gram182_run24.bind (run row36647Orientation.signs 8 0x4297928686a572547283827374928742854274518230712085a682a632749864)) = box36647_8_gram182_run32 := by decide +kernel

private def box36647_8_gram182_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram182_run32.bind (run row36647Orientation.signs 8 0x4297928686a572547283827374928742))).map Grid.toRows)
private def box36647_8_gram182_run40 : Option (Grid 11) := box36647_8_gram182_run40Rows.map Grid.ofRows
private theorem box36647_8_gram182_run40_eq : (box36647_8_gram182_run32.bind (run row36647Orientation.signs 8 0x4297928686a572547283827374928742)) = box36647_8_gram182_run40 := by decide +kernel

private theorem box36647_8_gram182_run : box36647_8_gram180_right.bind (run row36647Orientation.signs 48 0x4297928686a572547283827374928742854274518230712085a682a63274986486547254715470837492438287428061821085a682a6865492547254805460528061506140518041502185a642a681a67495a165216581949564916486546154) = box36647_8_gram182_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x4297928686a572547283827374928742854274518230712085a682a63274986486547254715470837492438287428061821085a682a6865492547254805460528061506140518041502185a642a681a67495a165216581949564916486546154 box36647_8_gram182_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x4297928686a572547283827374928742854274518230712085a682a63274986486547254715470837492438287428061821085a682a6865492547254805460528061506140518041502185a642a681a6 box36647_8_gram182_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x4297928686a572547283827374928742854274518230712085a682a63274986486547254715470837492438287428061821085a682a686549254725480546052 box36647_8_gram182_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x4297928686a572547283827374928742854274518230712085a682a63274986486547254715470837492438287428061 box36647_8_gram182_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x4297928686a572547283827374928742854274518230712085a682a632749864 box36647_8_gram182_run32_eq (box36647_8_gram182_run40_eq)))))

def box36647_8_gram182 : Tree 11 := .close 48 0x4297928686a572547283827374928742854274518230712085a682a63274986486547254715470837492438287428061821085a682a6865492547254805460528061506140518041502185a642a681a67495a165216581949564916486546154
private theorem box36647_8_gram182_checked : box36647_8_gram182.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram180_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram182_run (by decide +kernel)

def box36647_8_gram180 : Tree 11 := .split 23 0x85a68654321085a686543120321085a686546052506185a686a4615440515021312043a8a4656194915421544251 4 6 (-185463671228635) box36647_8_gram181 box36647_8_gram182
private theorem box36647_8_gram180_checked : box36647_8_gram180.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram179_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram180_run box36647_8_gram180_left_eq box36647_8_gram180_right_eq box36647_8_gram181_checked box36647_8_gram182_checked

private def box36647_8_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram179_right.bind (run row36647Orientation.signs 6 0x3210a0525021312021544251))).map Grid.toRows)
private def box36647_8_gram183_run0 : Option (Grid 11) := box36647_8_gram183_run0Rows.map Grid.ofRows
private theorem box36647_8_gram183_run0_eq : (box36647_8_gram179_right.bind (run row36647Orientation.signs 6 0x3210a0525021312021544251)) = box36647_8_gram183_run0 := by decide +kernel

private theorem box36647_8_gram183_run : box36647_8_gram179_right.bind (run row36647Orientation.signs 6 0x3210a0525021312021544251) = box36647_8_gram183_run0 :=
  box36647_8_gram183_run0_eq

private def box36647_8_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram183_run0 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram183_left : Option (Grid 11) := box36647_8_gram183_leftRows.map Grid.ofRows
private theorem box36647_8_gram183_left_eq : splitChild? row36647Orientation.signs box36647_8_gram183_run0 0 0 4 6 (-185463671228635) false = box36647_8_gram183_left := by decide +kernel

private def box36647_8_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram183_run0 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram183_right : Option (Grid 11) := box36647_8_gram183_rightRows.map Grid.ofRows
private theorem box36647_8_gram183_right_eq : splitChild? row36647Orientation.signs box36647_8_gram183_run0 0 0 4 6 (-185463671228635) true = box36647_8_gram183_right := by decide +kernel

private def box36647_8_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram183_left.bind (run row36647Orientation.signs 8 0x85a6865485a68654815485a6865485a6865485a686544051502185a681a686a4215442a6a46586946154))).map Grid.toRows)
private def box36647_8_gram184_run0 : Option (Grid 11) := box36647_8_gram184_run0Rows.map Grid.ofRows
private theorem box36647_8_gram184_run0_eq : (box36647_8_gram183_left.bind (run row36647Orientation.signs 8 0x85a6865485a68654815485a6865485a6865485a686544051502185a681a686a4215442a6a46586946154)) = box36647_8_gram184_run0 := by decide +kernel

private def box36647_8_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram184_run0.bind (run row36647Orientation.signs 8 0x85a6865485a68654815485a6865485a6865485a6865440515021))).map Grid.toRows)
private def box36647_8_gram184_run8 : Option (Grid 11) := box36647_8_gram184_run8Rows.map Grid.ofRows
private theorem box36647_8_gram184_run8_eq : (box36647_8_gram184_run0.bind (run row36647Orientation.signs 8 0x85a6865485a68654815485a6865485a6865485a6865440515021)) = box36647_8_gram184_run8 := by decide +kernel

private def box36647_8_gram184_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram184_run8.bind (run row36647Orientation.signs 5 0x85a6865485a686548154))).map Grid.toRows)
private def box36647_8_gram184_run16 : Option (Grid 11) := box36647_8_gram184_run16Rows.map Grid.ofRows
private theorem box36647_8_gram184_run16_eq : (box36647_8_gram184_run8.bind (run row36647Orientation.signs 5 0x85a6865485a686548154)) = box36647_8_gram184_run16 := by decide +kernel

private theorem box36647_8_gram184_run : box36647_8_gram183_left.bind (run row36647Orientation.signs 21 0x85a6865485a68654815485a6865485a6865485a686544051502185a681a686a4215442a6a46586946154) = box36647_8_gram184_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x85a6865485a68654815485a6865485a6865485a686544051502185a681a686a4215442a6a46586946154 box36647_8_gram184_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x85a6865485a68654815485a6865485a6865485a6865440515021 box36647_8_gram184_run8_eq (box36647_8_gram184_run16_eq))

private def box36647_8_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram184_run16 0 0 5 6 (109726581454583) false).map Grid.toRows)
private def box36647_8_gram184_left : Option (Grid 11) := box36647_8_gram184_leftRows.map Grid.ofRows
private theorem box36647_8_gram184_left_eq : splitChild? row36647Orientation.signs box36647_8_gram184_run16 0 0 5 6 (109726581454583) false = box36647_8_gram184_left := by decide +kernel

private def box36647_8_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram184_run16 0 0 5 6 (109726581454583) true).map Grid.toRows)
private def box36647_8_gram184_right : Option (Grid 11) := box36647_8_gram184_rightRows.map Grid.ofRows
private theorem box36647_8_gram184_right_eq : splitChild? row36647Orientation.signs box36647_8_gram184_run16 0 0 5 6 (109726581454583) true = box36647_8_gram184_right := by decide +kernel

private def box36647_8_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram184_left.bind (run row36647Orientation.signs 8 0x82738742745187207120821082a68065819487548654725491548154708360528742506180415021821085a642a67495a465a26521659564865481546154615260528041))).map Grid.toRows)
private def box36647_8_gram185_run0 : Option (Grid 11) := box36647_8_gram185_run0Rows.map Grid.ofRows
private theorem box36647_8_gram185_run0_eq : (box36647_8_gram184_left.bind (run row36647Orientation.signs 8 0x82738742745187207120821082a68065819487548654725491548154708360528742506180415021821085a642a67495a465a26521659564865481546154615260528041)) = box36647_8_gram185_run0 := by decide +kernel

private def box36647_8_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram185_run0.bind (run row36647Orientation.signs 8 0x82738742745187207120821082a68065819487548654725491548154708360528742506180415021821085a642a67495a465a265))).map Grid.toRows)
private def box36647_8_gram185_run8 : Option (Grid 11) := box36647_8_gram185_run8Rows.map Grid.ofRows
private theorem box36647_8_gram185_run8_eq : (box36647_8_gram185_run0.bind (run row36647Orientation.signs 8 0x82738742745187207120821082a68065819487548654725491548154708360528742506180415021821085a642a67495a465a265)) = box36647_8_gram185_run8 := by decide +kernel

private def box36647_8_gram185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram185_run8.bind (run row36647Orientation.signs 8 0x82738742745187207120821082a680658194875486547254915481547083605287425061))).map Grid.toRows)
private def box36647_8_gram185_run16 : Option (Grid 11) := box36647_8_gram185_run16Rows.map Grid.ofRows
private theorem box36647_8_gram185_run16_eq : (box36647_8_gram185_run8.bind (run row36647Orientation.signs 8 0x82738742745187207120821082a680658194875486547254915481547083605287425061)) = box36647_8_gram185_run16 := by decide +kernel

private def box36647_8_gram185_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram185_run16.bind (run row36647Orientation.signs 8 0x82738742745187207120821082a6806581948754))).map Grid.toRows)
private def box36647_8_gram185_run24 : Option (Grid 11) := box36647_8_gram185_run24Rows.map Grid.ofRows
private theorem box36647_8_gram185_run24_eq : (box36647_8_gram185_run16.bind (run row36647Orientation.signs 8 0x82738742745187207120821082a6806581948754)) = box36647_8_gram185_run24 := by decide +kernel

private def box36647_8_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram185_run24.bind (run row36647Orientation.signs 2 0x82738742))).map Grid.toRows)
private def box36647_8_gram185_run32 : Option (Grid 11) := box36647_8_gram185_run32Rows.map Grid.ofRows
private theorem box36647_8_gram185_run32_eq : (box36647_8_gram185_run24.bind (run row36647Orientation.signs 2 0x82738742)) = box36647_8_gram185_run32 := by decide +kernel

private theorem box36647_8_gram185_run : box36647_8_gram184_left.bind (run row36647Orientation.signs 34 0x82738742745187207120821082a68065819487548654725491548154708360528742506180415021821085a642a67495a465a26521659564865481546154615260528041) = box36647_8_gram185_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x82738742745187207120821082a68065819487548654725491548154708360528742506180415021821085a642a67495a465a26521659564865481546154615260528041 box36647_8_gram185_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x82738742745187207120821082a68065819487548654725491548154708360528742506180415021821085a642a67495a465a265 box36647_8_gram185_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x82738742745187207120821082a680658194875486547254915481547083605287425061 box36647_8_gram185_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x82738742745187207120821082a6806581948754 box36647_8_gram185_run24_eq (box36647_8_gram185_run32_eq))))

def box36647_8_gram185 : Tree 11 := .close 34 0x82738742745187207120821082a68065819487548654725491548154708360528742506180415021821085a642a67495a465a26521659564865481546154615260528041
private theorem box36647_8_gram185_checked : box36647_8_gram185.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram184_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram185_run (by decide +kernel)

private def box36647_8_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram184_right.bind (run row36647Orientation.signs 8 0x742040a842a640858065a0845084865472547083a452605287424081506140518120821085a682a642a6806586547254a45260525061a021502185a67495a465a265a165216595648654615461526052))).map Grid.toRows)
private def box36647_8_gram186_run0 : Option (Grid 11) := box36647_8_gram186_run0Rows.map Grid.ofRows
private theorem box36647_8_gram186_run0_eq : (box36647_8_gram184_right.bind (run row36647Orientation.signs 8 0x742040a842a640858065a0845084865472547083a452605287424081506140518120821085a682a642a6806586547254a45260525061a021502185a67495a465a265a165216595648654615461526052)) = box36647_8_gram186_run0 := by decide +kernel

private def box36647_8_gram186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram186_run0.bind (run row36647Orientation.signs 8 0x742040a842a640858065a0845084865472547083a452605287424081506140518120821085a682a642a6806586547254a45260525061a021502185a67495a465))).map Grid.toRows)
private def box36647_8_gram186_run8 : Option (Grid 11) := box36647_8_gram186_run8Rows.map Grid.ofRows
private theorem box36647_8_gram186_run8_eq : (box36647_8_gram186_run0.bind (run row36647Orientation.signs 8 0x742040a842a640858065a0845084865472547083a452605287424081506140518120821085a682a642a6806586547254a45260525061a021502185a67495a465)) = box36647_8_gram186_run8 := by decide +kernel

private def box36647_8_gram186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram186_run8.bind (run row36647Orientation.signs 8 0x742040a842a640858065a0845084865472547083a452605287424081506140518120821085a682a642a6806586547254))).map Grid.toRows)
private def box36647_8_gram186_run16 : Option (Grid 11) := box36647_8_gram186_run16Rows.map Grid.ofRows
private theorem box36647_8_gram186_run16_eq : (box36647_8_gram186_run8.bind (run row36647Orientation.signs 8 0x742040a842a640858065a0845084865472547083a452605287424081506140518120821085a682a642a6806586547254)) = box36647_8_gram186_run16 := by decide +kernel

private def box36647_8_gram186_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram186_run16.bind (run row36647Orientation.signs 8 0x742040a842a640858065a0845084865472547083a45260528742408150614051))).map Grid.toRows)
private def box36647_8_gram186_run24 : Option (Grid 11) := box36647_8_gram186_run24Rows.map Grid.ofRows
private theorem box36647_8_gram186_run24_eq : (box36647_8_gram186_run16.bind (run row36647Orientation.signs 8 0x742040a842a640858065a0845084865472547083a45260528742408150614051)) = box36647_8_gram186_run24 := by decide +kernel

private def box36647_8_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram186_run24.bind (run row36647Orientation.signs 8 0x742040a842a640858065a08450848654))).map Grid.toRows)
private def box36647_8_gram186_run32 : Option (Grid 11) := box36647_8_gram186_run32Rows.map Grid.ofRows
private theorem box36647_8_gram186_run32_eq : (box36647_8_gram186_run24.bind (run row36647Orientation.signs 8 0x742040a842a640858065a08450848654)) = box36647_8_gram186_run32 := by decide +kernel

private theorem box36647_8_gram186_run : box36647_8_gram184_right.bind (run row36647Orientation.signs 40 0x742040a842a640858065a0845084865472547083a452605287424081506140518120821085a682a642a6806586547254a45260525061a021502185a67495a465a265a165216595648654615461526052) = box36647_8_gram186_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x742040a842a640858065a0845084865472547083a452605287424081506140518120821085a682a642a6806586547254a45260525061a021502185a67495a465a265a165216595648654615461526052 box36647_8_gram186_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x742040a842a640858065a0845084865472547083a452605287424081506140518120821085a682a642a6806586547254a45260525061a021502185a67495a465 box36647_8_gram186_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x742040a842a640858065a0845084865472547083a452605287424081506140518120821085a682a642a6806586547254 box36647_8_gram186_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x742040a842a640858065a0845084865472547083a45260528742408150614051 box36647_8_gram186_run24_eq (box36647_8_gram186_run32_eq))))

def box36647_8_gram186 : Tree 11 := .close 40 0x742040a842a640858065a0845084865472547083a452605287424081506140518120821085a682a642a6806586547254a45260525061a021502185a67495a465a265a165216595648654615461526052
private theorem box36647_8_gram186_checked : box36647_8_gram186.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram184_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram186_run (by decide +kernel)

def box36647_8_gram184 : Tree 11 := .split 21 0x85a6865485a68654815485a6865485a6865485a686544051502185a681a686a4215442a6a46586946154 5 6 (109726581454583) box36647_8_gram185 box36647_8_gram186
private theorem box36647_8_gram184_checked : box36647_8_gram184.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram183_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram184_run box36647_8_gram184_left_eq box36647_8_gram184_right_eq box36647_8_gram185_checked box36647_8_gram186_checked

private def box36647_8_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram183_right.bind (run row36647Orientation.signs 8 0x81a6a1658694819491646154546264526152654242a6a465))).map Grid.toRows)
private def box36647_8_gram187_run0 : Option (Grid 11) := box36647_8_gram187_run0Rows.map Grid.ofRows
private theorem box36647_8_gram187_run0_eq : (box36647_8_gram183_right.bind (run row36647Orientation.signs 8 0x81a6a1658694819491646154546264526152654242a6a465)) = box36647_8_gram187_run0 := by decide +kernel

private def box36647_8_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram187_run0.bind (run row36647Orientation.signs 4 0x81a6a16586948194))).map Grid.toRows)
private def box36647_8_gram187_run8 : Option (Grid 11) := box36647_8_gram187_run8Rows.map Grid.ofRows
private theorem box36647_8_gram187_run8_eq : (box36647_8_gram187_run0.bind (run row36647Orientation.signs 4 0x81a6a16586948194)) = box36647_8_gram187_run8 := by decide +kernel

private theorem box36647_8_gram187_run : box36647_8_gram183_right.bind (run row36647Orientation.signs 12 0x81a6a1658694819491646154546264526152654242a6a465) = box36647_8_gram187_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x81a6a1658694819491646154546264526152654242a6a465 box36647_8_gram187_run0_eq (box36647_8_gram187_run8_eq)

def box36647_8_gram187 : Tree 11 := .close 12 0x81a6a1658694819491646154546264526152654242a6a465
private theorem box36647_8_gram187_checked : box36647_8_gram187.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram183_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram187_run (by decide +kernel)

def box36647_8_gram183 : Tree 11 := .split 6 0x3210a0525021312021544251 4 6 (-185463671228635) box36647_8_gram184 box36647_8_gram187
private theorem box36647_8_gram183_checked : box36647_8_gram183.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram179_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram183_run box36647_8_gram183_left_eq box36647_8_gram183_right_eq box36647_8_gram184_checked box36647_8_gram187_checked

def box36647_8_gram179 : Tree 11 := .split 9 0x2165615221a66194915442a6a465a2659564 4 5 (33989491680531) box36647_8_gram180 box36647_8_gram183
private theorem box36647_8_gram179_checked : box36647_8_gram179.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram178_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram179_run box36647_8_gram179_left_eq box36647_8_gram179_right_eq box36647_8_gram180_checked box36647_8_gram183_checked

private def box36647_8_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram178_right.bind (run row36647Orientation.signs 2 0x42a6a265))).map Grid.toRows)
private def box36647_8_gram188_run0 : Option (Grid 11) := box36647_8_gram188_run0Rows.map Grid.ofRows
private theorem box36647_8_gram188_run0_eq : (box36647_8_gram178_right.bind (run row36647Orientation.signs 2 0x42a6a265)) = box36647_8_gram188_run0 := by decide +kernel

private theorem box36647_8_gram188_run : box36647_8_gram178_right.bind (run row36647Orientation.signs 2 0x42a6a265) = box36647_8_gram188_run0 :=
  box36647_8_gram188_run0_eq

private def box36647_8_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram188_run0 0 0 4 5 (33989491680531) false).map Grid.toRows)
private def box36647_8_gram188_left : Option (Grid 11) := box36647_8_gram188_leftRows.map Grid.ofRows
private theorem box36647_8_gram188_left_eq : splitChild? row36647Orientation.signs box36647_8_gram188_run0 0 0 4 5 (33989491680531) false = box36647_8_gram188_left := by decide +kernel

private def box36647_8_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram188_run0 0 0 4 5 (33989491680531) true).map Grid.toRows)
private def box36647_8_gram188_right : Option (Grid 11) := box36647_8_gram188_rightRows.map Grid.ofRows
private theorem box36647_8_gram188_right_eq : splitChild? row36647Orientation.signs box36647_8_gram188_run0 0 0 4 5 (33989491680531) true = box36647_8_gram188_right := by decide +kernel

private def box36647_8_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram188_left.bind (run row36647Orientation.signs 2 0x61949154))).map Grid.toRows)
private def box36647_8_gram189_run0 : Option (Grid 11) := box36647_8_gram189_run0Rows.map Grid.ofRows
private theorem box36647_8_gram189_run0_eq : (box36647_8_gram188_left.bind (run row36647Orientation.signs 2 0x61949154)) = box36647_8_gram189_run0 := by decide +kernel

private theorem box36647_8_gram189_run : box36647_8_gram188_left.bind (run row36647Orientation.signs 2 0x61949154) = box36647_8_gram189_run0 :=
  box36647_8_gram189_run0_eq

private def box36647_8_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram189_run0 0 0 5 6 (134972278045933) false).map Grid.toRows)
private def box36647_8_gram189_left : Option (Grid 11) := box36647_8_gram189_leftRows.map Grid.ofRows
private theorem box36647_8_gram189_left_eq : splitChild? row36647Orientation.signs box36647_8_gram189_run0 0 0 5 6 (134972278045933) false = box36647_8_gram189_left := by decide +kernel

private def box36647_8_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram189_run0 0 0 5 6 (134972278045933) true).map Grid.toRows)
private def box36647_8_gram189_right : Option (Grid 11) := box36647_8_gram189_rightRows.map Grid.ofRows
private theorem box36647_8_gram189_right_eq : splitChild? row36647Orientation.signs box36647_8_gram189_run0 0 0 5 6 (134972278045933) true = box36647_8_gram189_right := by decide +kernel

private def box36647_8_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram189_left.bind (run row36647Orientation.signs 8 0x85a6865460525061312085a6865485a68654615461526052502185a68654215485a6216586a4619491546152425121a6a465a26542659564))).map Grid.toRows)
private def box36647_8_gram190_run0 : Option (Grid 11) := box36647_8_gram190_run0Rows.map Grid.ofRows
private theorem box36647_8_gram190_run0_eq : (box36647_8_gram189_left.bind (run row36647Orientation.signs 8 0x85a6865460525061312085a6865485a68654615461526052502185a68654215485a6216586a4619491546152425121a6a465a26542659564)) = box36647_8_gram190_run0 := by decide +kernel

private def box36647_8_gram190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram190_run0.bind (run row36647Orientation.signs 8 0x85a6865460525061312085a6865485a68654615461526052502185a68654215485a6216586a46194))).map Grid.toRows)
private def box36647_8_gram190_run8 : Option (Grid 11) := box36647_8_gram190_run8Rows.map Grid.ofRows
private theorem box36647_8_gram190_run8_eq : (box36647_8_gram190_run0.bind (run row36647Orientation.signs 8 0x85a6865460525061312085a6865485a68654615461526052502185a68654215485a6216586a46194)) = box36647_8_gram190_run8 := by decide +kernel

private def box36647_8_gram190_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram190_run8.bind (run row36647Orientation.signs 8 0x85a6865460525061312085a6865485a68654615461526052))).map Grid.toRows)
private def box36647_8_gram190_run16 : Option (Grid 11) := box36647_8_gram190_run16Rows.map Grid.ofRows
private theorem box36647_8_gram190_run16_eq : (box36647_8_gram190_run8.bind (run row36647Orientation.signs 8 0x85a6865460525061312085a6865485a68654615461526052)) = box36647_8_gram190_run16 := by decide +kernel

private def box36647_8_gram190_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram190_run16.bind (run row36647Orientation.signs 4 0x85a6865460525061))).map Grid.toRows)
private def box36647_8_gram190_run24 : Option (Grid 11) := box36647_8_gram190_run24Rows.map Grid.ofRows
private theorem box36647_8_gram190_run24_eq : (box36647_8_gram190_run16.bind (run row36647Orientation.signs 4 0x85a6865460525061)) = box36647_8_gram190_run24 := by decide +kernel

private theorem box36647_8_gram190_run : box36647_8_gram189_left.bind (run row36647Orientation.signs 28 0x85a6865460525061312085a6865485a68654615461526052502185a68654215485a6216586a4619491546152425121a6a465a26542659564) = box36647_8_gram190_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x85a6865460525061312085a6865485a68654615461526052502185a68654215485a6216586a4619491546152425121a6a465a26542659564 box36647_8_gram190_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x85a6865460525061312085a6865485a68654615461526052502185a68654215485a6216586a46194 box36647_8_gram190_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x85a6865460525061312085a6865485a68654615461526052 box36647_8_gram190_run16_eq (box36647_8_gram190_run24_eq)))

private def box36647_8_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram190_run24 0 0 4 6 (-185753101261021) false).map Grid.toRows)
private def box36647_8_gram190_left : Option (Grid 11) := box36647_8_gram190_leftRows.map Grid.ofRows
private theorem box36647_8_gram190_left_eq : splitChild? row36647Orientation.signs box36647_8_gram190_run24 0 0 4 6 (-185753101261021) false = box36647_8_gram190_left := by decide +kernel

private def box36647_8_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram190_run24 0 0 4 6 (-185753101261021) true).map Grid.toRows)
private def box36647_8_gram190_right : Option (Grid 11) := box36647_8_gram190_rightRows.map Grid.ofRows
private theorem box36647_8_gram190_right_eq : splitChild? row36647Orientation.signs box36647_8_gram190_run24 0 0 4 6 (-185753101261021) true = box36647_8_gram190_right := by decide +kernel

private def box36647_8_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram190_left.bind (run row36647Orientation.signs 8 0x8043438243724081804132808120821082a680658654506185a681a67495869495648654615440513210))).map Grid.toRows)
private def box36647_8_gram191_run0 : Option (Grid 11) := box36647_8_gram191_run0Rows.map Grid.ofRows
private theorem box36647_8_gram191_run0_eq : (box36647_8_gram190_left.bind (run row36647Orientation.signs 8 0x8043438243724081804132808120821082a680658654506185a681a67495869495648654615440513210)) = box36647_8_gram191_run0 := by decide +kernel

private def box36647_8_gram191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram191_run0.bind (run row36647Orientation.signs 8 0x8043438243724081804132808120821082a680658654506185a6))).map Grid.toRows)
private def box36647_8_gram191_run8 : Option (Grid 11) := box36647_8_gram191_run8Rows.map Grid.ofRows
private theorem box36647_8_gram191_run8_eq : (box36647_8_gram191_run0.bind (run row36647Orientation.signs 8 0x8043438243724081804132808120821082a680658654506185a6)) = box36647_8_gram191_run8 := by decide +kernel

private def box36647_8_gram191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram191_run8.bind (run row36647Orientation.signs 5 0x80434382437240818041))).map Grid.toRows)
private def box36647_8_gram191_run16 : Option (Grid 11) := box36647_8_gram191_run16Rows.map Grid.ofRows
private theorem box36647_8_gram191_run16_eq : (box36647_8_gram191_run8.bind (run row36647Orientation.signs 5 0x80434382437240818041)) = box36647_8_gram191_run16 := by decide +kernel

private theorem box36647_8_gram191_run : box36647_8_gram190_left.bind (run row36647Orientation.signs 21 0x8043438243724081804132808120821082a680658654506185a681a67495869495648654615440513210) = box36647_8_gram191_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x8043438243724081804132808120821082a680658654506185a681a67495869495648654615440513210 box36647_8_gram191_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x8043438243724081804132808120821082a680658654506185a6 box36647_8_gram191_run8_eq (box36647_8_gram191_run16_eq))

def box36647_8_gram191 : Tree 11 := .close 21 0x8043438243724081804132808120821082a680658654506185a681a67495869495648654615440513210
private theorem box36647_8_gram191_checked : box36647_8_gram191.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram190_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram191_run (by decide +kernel)

private def box36647_8_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram190_right.bind (run row36647Orientation.signs 8 0x108282a1806186418120821082a681a6a1652165806581949164865461545061))).map Grid.toRows)
private def box36647_8_gram192_run0 : Option (Grid 11) := box36647_8_gram192_run0Rows.map Grid.ofRows
private theorem box36647_8_gram192_run0_eq : (box36647_8_gram190_right.bind (run row36647Orientation.signs 8 0x108282a1806186418120821082a681a6a1652165806581949164865461545061)) = box36647_8_gram192_run0 := by decide +kernel

private def box36647_8_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram192_run0.bind (run row36647Orientation.signs 8 0x108282a1806186418120821082a681a6))).map Grid.toRows)
private def box36647_8_gram192_run8 : Option (Grid 11) := box36647_8_gram192_run8Rows.map Grid.ofRows
private theorem box36647_8_gram192_run8_eq : (box36647_8_gram192_run0.bind (run row36647Orientation.signs 8 0x108282a1806186418120821082a681a6)) = box36647_8_gram192_run8 := by decide +kernel

private theorem box36647_8_gram192_run : box36647_8_gram190_right.bind (run row36647Orientation.signs 16 0x108282a1806186418120821082a681a6a1652165806581949164865461545061) = box36647_8_gram192_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x108282a1806186418120821082a681a6a1652165806581949164865461545061 box36647_8_gram192_run0_eq (box36647_8_gram192_run8_eq)

def box36647_8_gram192 : Tree 11 := .close 16 0x108282a1806186418120821082a681a6a1652165806581949164865461545061
private theorem box36647_8_gram192_checked : box36647_8_gram192.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram190_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram192_run (by decide +kernel)

def box36647_8_gram190 : Tree 11 := .split 28 0x85a6865460525061312085a6865485a68654615461526052502185a68654215485a6216586a4619491546152425121a6a465a26542659564 4 6 (-185753101261021) box36647_8_gram191 box36647_8_gram192
private theorem box36647_8_gram190_checked : box36647_8_gram190.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram189_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram190_run box36647_8_gram190_left_eq box36647_8_gram190_right_eq box36647_8_gram191_checked box36647_8_gram192_checked

private def box36647_8_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram189_right.bind (run row36647Orientation.signs 8 0x6052506190416152405150212154a06260524251216521a661949154615221a6a465a26542659564))).map Grid.toRows)
private def box36647_8_gram193_run0 : Option (Grid 11) := box36647_8_gram193_run0Rows.map Grid.ofRows
private theorem box36647_8_gram193_run0_eq : (box36647_8_gram189_right.bind (run row36647Orientation.signs 8 0x6052506190416152405150212154a06260524251216521a661949154615221a6a465a26542659564)) = box36647_8_gram193_run0 := by decide +kernel

private def box36647_8_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram193_run0.bind (run row36647Orientation.signs 8 0x6052506190416152405150212154a06260524251216521a6))).map Grid.toRows)
private def box36647_8_gram193_run8 : Option (Grid 11) := box36647_8_gram193_run8Rows.map Grid.ofRows
private theorem box36647_8_gram193_run8_eq : (box36647_8_gram193_run0.bind (run row36647Orientation.signs 8 0x6052506190416152405150212154a06260524251216521a6)) = box36647_8_gram193_run8 := by decide +kernel

private def box36647_8_gram193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram193_run8.bind (run row36647Orientation.signs 4 0x6052506190416152))).map Grid.toRows)
private def box36647_8_gram193_run16 : Option (Grid 11) := box36647_8_gram193_run16Rows.map Grid.ofRows
private theorem box36647_8_gram193_run16_eq : (box36647_8_gram193_run8.bind (run row36647Orientation.signs 4 0x6052506190416152)) = box36647_8_gram193_run16 := by decide +kernel

private theorem box36647_8_gram193_run : box36647_8_gram189_right.bind (run row36647Orientation.signs 20 0x6052506190416152405150212154a06260524251216521a661949154615221a6a465a26542659564) = box36647_8_gram193_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x6052506190416152405150212154a06260524251216521a661949154615221a6a465a26542659564 box36647_8_gram193_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x6052506190416152405150212154a06260524251216521a6 box36647_8_gram193_run8_eq (box36647_8_gram193_run16_eq))

private def box36647_8_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram193_run16 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram193_left : Option (Grid 11) := box36647_8_gram193_leftRows.map Grid.ofRows
private theorem box36647_8_gram193_left_eq : splitChild? row36647Orientation.signs box36647_8_gram193_run16 0 0 4 6 (-185463671228635) false = box36647_8_gram193_left := by decide +kernel

private def box36647_8_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram193_run16 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram193_right : Option (Grid 11) := box36647_8_gram193_rightRows.map Grid.ofRows
private theorem box36647_8_gram193_right_eq : splitChild? row36647Orientation.signs box36647_8_gram193_run16 0 0 4 6 (-185463671228635) true = box36647_8_gram193_right := by decide +kernel

private def box36647_8_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram193_left.bind (run row36647Orientation.signs 8 0x40a8a498a084408140518041812082a9806598548654a961a06185a682a6865491546052506185a681a6a465a16586a48694a96495646154))).map Grid.toRows)
private def box36647_8_gram194_run0 : Option (Grid 11) := box36647_8_gram194_run0Rows.map Grid.ofRows
private theorem box36647_8_gram194_run0_eq : (box36647_8_gram193_left.bind (run row36647Orientation.signs 8 0x40a8a498a084408140518041812082a9806598548654a961a06185a682a6865491546052506185a681a6a465a16586a48694a96495646154)) = box36647_8_gram194_run0 := by decide +kernel

private def box36647_8_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram194_run0.bind (run row36647Orientation.signs 8 0x40a8a498a084408140518041812082a9806598548654a961a06185a682a6865491546052506185a6))).map Grid.toRows)
private def box36647_8_gram194_run8 : Option (Grid 11) := box36647_8_gram194_run8Rows.map Grid.ofRows
private theorem box36647_8_gram194_run8_eq : (box36647_8_gram194_run0.bind (run row36647Orientation.signs 8 0x40a8a498a084408140518041812082a9806598548654a961a06185a682a6865491546052506185a6)) = box36647_8_gram194_run8 := by decide +kernel

private def box36647_8_gram194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram194_run8.bind (run row36647Orientation.signs 8 0x40a8a498a084408140518041812082a9806598548654a961))).map Grid.toRows)
private def box36647_8_gram194_run16 : Option (Grid 11) := box36647_8_gram194_run16Rows.map Grid.ofRows
private theorem box36647_8_gram194_run16_eq : (box36647_8_gram194_run8.bind (run row36647Orientation.signs 8 0x40a8a498a084408140518041812082a9806598548654a961)) = box36647_8_gram194_run16 := by decide +kernel

private def box36647_8_gram194_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram194_run16.bind (run row36647Orientation.signs 4 0x40a8a498a0844081))).map Grid.toRows)
private def box36647_8_gram194_run24 : Option (Grid 11) := box36647_8_gram194_run24Rows.map Grid.ofRows
private theorem box36647_8_gram194_run24_eq : (box36647_8_gram194_run16.bind (run row36647Orientation.signs 4 0x40a8a498a0844081)) = box36647_8_gram194_run24 := by decide +kernel

private theorem box36647_8_gram194_run : box36647_8_gram193_left.bind (run row36647Orientation.signs 28 0x40a8a498a084408140518041812082a9806598548654a961a06185a682a6865491546052506185a681a6a465a16586a48694a96495646154) = box36647_8_gram194_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x40a8a498a084408140518041812082a9806598548654a961a06185a682a6865491546052506185a681a6a465a16586a48694a96495646154 box36647_8_gram194_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x40a8a498a084408140518041812082a9806598548654a961a06185a682a6865491546052506185a6 box36647_8_gram194_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x40a8a498a084408140518041812082a9806598548654a961 box36647_8_gram194_run16_eq (box36647_8_gram194_run24_eq)))

def box36647_8_gram194 : Tree 11 := .close 28 0x40a8a498a084408140518041812082a9806598548654a961a06185a682a6865491546052506185a681a6a465a16586a48694a96495646154
private theorem box36647_8_gram194_checked : box36647_8_gram194.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram193_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram194_run (by decide +kernel)

private def box36647_8_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram193_right.bind (run row36647Orientation.signs 8 0x914090a840a8806586a4a96498549054a45264526052a06150614051502185a6a4654265a165216586a495646154))).map Grid.toRows)
private def box36647_8_gram195_run0 : Option (Grid 11) := box36647_8_gram195_run0Rows.map Grid.ofRows
private theorem box36647_8_gram195_run0_eq : (box36647_8_gram193_right.bind (run row36647Orientation.signs 8 0x914090a840a8806586a4a96498549054a45264526052a06150614051502185a6a4654265a165216586a495646154)) = box36647_8_gram195_run0 := by decide +kernel

private def box36647_8_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram195_run0.bind (run row36647Orientation.signs 8 0x914090a840a8806586a4a96498549054a45264526052a061506140515021))).map Grid.toRows)
private def box36647_8_gram195_run8 : Option (Grid 11) := box36647_8_gram195_run8Rows.map Grid.ofRows
private theorem box36647_8_gram195_run8_eq : (box36647_8_gram195_run0.bind (run row36647Orientation.signs 8 0x914090a840a8806586a4a96498549054a45264526052a061506140515021)) = box36647_8_gram195_run8 := by decide +kernel

private def box36647_8_gram195_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram195_run8.bind (run row36647Orientation.signs 7 0x914090a840a8806586a4a9649854))).map Grid.toRows)
private def box36647_8_gram195_run16 : Option (Grid 11) := box36647_8_gram195_run16Rows.map Grid.ofRows
private theorem box36647_8_gram195_run16_eq : (box36647_8_gram195_run8.bind (run row36647Orientation.signs 7 0x914090a840a8806586a4a9649854)) = box36647_8_gram195_run16 := by decide +kernel

private theorem box36647_8_gram195_run : box36647_8_gram193_right.bind (run row36647Orientation.signs 23 0x914090a840a8806586a4a96498549054a45264526052a06150614051502185a6a4654265a165216586a495646154) = box36647_8_gram195_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x914090a840a8806586a4a96498549054a45264526052a06150614051502185a6a4654265a165216586a495646154 box36647_8_gram195_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x914090a840a8806586a4a96498549054a45264526052a061506140515021 box36647_8_gram195_run8_eq (box36647_8_gram195_run16_eq))

def box36647_8_gram195 : Tree 11 := .close 23 0x914090a840a8806586a4a96498549054a45264526052a06150614051502185a6a4654265a165216586a495646154
private theorem box36647_8_gram195_checked : box36647_8_gram195.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram193_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram195_run (by decide +kernel)

def box36647_8_gram193 : Tree 11 := .split 20 0x6052506190416152405150212154a06260524251216521a661949154615221a6a465a26542659564 4 6 (-185463671228635) box36647_8_gram194 box36647_8_gram195
private theorem box36647_8_gram193_checked : box36647_8_gram193.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram189_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram193_run box36647_8_gram193_left_eq box36647_8_gram193_right_eq box36647_8_gram194_checked box36647_8_gram195_checked

def box36647_8_gram189 : Tree 11 := .split 2 0x61949154 5 6 (134972278045933) box36647_8_gram190 box36647_8_gram193
private theorem box36647_8_gram189_checked : box36647_8_gram189.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram188_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram189_run box36647_8_gram189_left_eq box36647_8_gram189_right_eq box36647_8_gram190_checked box36647_8_gram193_checked

private def box36647_8_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram188_right.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_8_gram196_run0 : Option (Grid 11) := box36647_8_gram196_run0Rows.map Grid.ofRows
private theorem box36647_8_gram196_run0_eq : (box36647_8_gram188_right.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_8_gram196_run0 := by decide +kernel

private theorem box36647_8_gram196_run : box36647_8_gram188_right.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_8_gram196_run0 :=
  box36647_8_gram196_run0_eq

private def box36647_8_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram196_run0 0 0 5 6 (134972278045933) false).map Grid.toRows)
private def box36647_8_gram196_left : Option (Grid 11) := box36647_8_gram196_leftRows.map Grid.ofRows
private theorem box36647_8_gram196_left_eq : splitChild? row36647Orientation.signs box36647_8_gram196_run0 0 0 5 6 (134972278045933) false = box36647_8_gram196_left := by decide +kernel

private def box36647_8_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram196_run0 0 0 5 6 (134972278045933) true).map Grid.toRows)
private def box36647_8_gram196_right : Option (Grid 11) := box36647_8_gram196_rightRows.map Grid.ofRows
private theorem box36647_8_gram196_right_eq : splitChild? row36647Orientation.signs box36647_8_gram196_run0 0 0 5 6 (134972278045933) true = box36647_8_gram196_right := by decide +kernel

private def box36647_8_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram196_left.bind (run row36647Orientation.signs 8 0x85a6865450613120321085a68654605250613120321085a66154615260525021312086a48694a96495642154a4526452a05250614251a465216564526152425121a6a2654265))).map Grid.toRows)
private def box36647_8_gram197_run0 : Option (Grid 11) := box36647_8_gram197_run0Rows.map Grid.ofRows
private theorem box36647_8_gram197_run0_eq : (box36647_8_gram196_left.bind (run row36647Orientation.signs 8 0x85a6865450613120321085a68654605250613120321085a66154615260525021312086a48694a96495642154a4526452a05250614251a465216564526152425121a6a2654265)) = box36647_8_gram197_run0 := by decide +kernel

private def box36647_8_gram197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram197_run0.bind (run row36647Orientation.signs 8 0x85a6865450613120321085a68654605250613120321085a66154615260525021312086a48694a96495642154a4526452a05250614251))).map Grid.toRows)
private def box36647_8_gram197_run8 : Option (Grid 11) := box36647_8_gram197_run8Rows.map Grid.ofRows
private theorem box36647_8_gram197_run8_eq : (box36647_8_gram197_run0.bind (run row36647Orientation.signs 8 0x85a6865450613120321085a68654605250613120321085a66154615260525021312086a48694a96495642154a4526452a05250614251)) = box36647_8_gram197_run8 := by decide +kernel

private def box36647_8_gram197_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram197_run8.bind (run row36647Orientation.signs 8 0x85a6865450613120321085a68654605250613120321085a66154615260525021312086a48694))).map Grid.toRows)
private def box36647_8_gram197_run16 : Option (Grid 11) := box36647_8_gram197_run16Rows.map Grid.ofRows
private theorem box36647_8_gram197_run16_eq : (box36647_8_gram197_run8.bind (run row36647Orientation.signs 8 0x85a6865450613120321085a68654605250613120321085a66154615260525021312086a48694)) = box36647_8_gram197_run16 := by decide +kernel

private def box36647_8_gram197_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram197_run16.bind (run row36647Orientation.signs 8 0x85a6865450613120321085a686546052506131203210))).map Grid.toRows)
private def box36647_8_gram197_run24 : Option (Grid 11) := box36647_8_gram197_run24Rows.map Grid.ofRows
private theorem box36647_8_gram197_run24_eq : (box36647_8_gram197_run16.bind (run row36647Orientation.signs 8 0x85a6865450613120321085a686546052506131203210)) = box36647_8_gram197_run24 := by decide +kernel

private def box36647_8_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram197_run24.bind (run row36647Orientation.signs 3 0x85a686545061))).map Grid.toRows)
private def box36647_8_gram197_run32 : Option (Grid 11) := box36647_8_gram197_run32Rows.map Grid.ofRows
private theorem box36647_8_gram197_run32_eq : (box36647_8_gram197_run24.bind (run row36647Orientation.signs 3 0x85a686545061)) = box36647_8_gram197_run32 := by decide +kernel

private theorem box36647_8_gram197_run : box36647_8_gram196_left.bind (run row36647Orientation.signs 35 0x85a6865450613120321085a68654605250613120321085a66154615260525021312086a48694a96495642154a4526452a05250614251a465216564526152425121a6a2654265) = box36647_8_gram197_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x85a6865450613120321085a68654605250613120321085a66154615260525021312086a48694a96495642154a4526452a05250614251a465216564526152425121a6a2654265 box36647_8_gram197_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x85a6865450613120321085a68654605250613120321085a66154615260525021312086a48694a96495642154a4526452a05250614251 box36647_8_gram197_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x85a6865450613120321085a68654605250613120321085a66154615260525021312086a48694 box36647_8_gram197_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x85a6865450613120321085a686546052506131203210 box36647_8_gram197_run24_eq (box36647_8_gram197_run32_eq))))

private def box36647_8_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram197_run32 0 0 4 6 (-186969385213982) false).map Grid.toRows)
private def box36647_8_gram197_left : Option (Grid 11) := box36647_8_gram197_leftRows.map Grid.ofRows
private theorem box36647_8_gram197_left_eq : splitChild? row36647Orientation.signs box36647_8_gram197_run32 0 0 4 6 (-186969385213982) false = box36647_8_gram197_left := by decide +kernel

private def box36647_8_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram197_run32 0 0 4 6 (-186969385213982) true).map Grid.toRows)
private def box36647_8_gram197_right : Option (Grid 11) := box36647_8_gram197_rightRows.map Grid.ofRows
private theorem box36647_8_gram197_right_eq : splitChild? row36647Orientation.signs box36647_8_gram197_run32 0 0 4 6 (-186969385213982) true = box36647_8_gram197_right := by decide +kernel

private def box36647_8_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram197_left.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a4984382a961a061821082a982a69276985491548154a9617651804143a885a681a6a465a16521658694956486549154615440513210))).map Grid.toRows)
private def box36647_8_gram198_run0 : Option (Grid 11) := box36647_8_gram198_run0Rows.map Grid.ofRows
private theorem box36647_8_gram198_run0_eq : (box36647_8_gram197_left.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a4984382a961a061821082a982a69276985491548154a9617651804143a885a681a6a465a16521658694956486549154615440513210)) = box36647_8_gram198_run0 := by decide +kernel

private def box36647_8_gram198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram198_run0.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a4984382a961a061821082a982a69276985491548154a9617651804143a885a681a6a465a165))).map Grid.toRows)
private def box36647_8_gram198_run8 : Option (Grid 11) := box36647_8_gram198_run8Rows.map Grid.ofRows
private theorem box36647_8_gram198_run8_eq : (box36647_8_gram198_run0.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a4984382a961a061821082a982a69276985491548154a9617651804143a885a681a6a465a165)) = box36647_8_gram198_run8 := by decide +kernel

private def box36647_8_gram198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram198_run8.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a4984382a961a061821082a982a69276985491548154))).map Grid.toRows)
private def box36647_8_gram198_run16 : Option (Grid 11) := box36647_8_gram198_run16Rows.map Grid.ofRows
private theorem box36647_8_gram198_run16_eq : (box36647_8_gram198_run8.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a4984382a961a061821082a982a69276985491548154)) = box36647_8_gram198_run16 := by decide +kernel

private def box36647_8_gram198_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram198_run16.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a4984382a961))).map Grid.toRows)
private def box36647_8_gram198_run24 : Option (Grid 11) := box36647_8_gram198_run24Rows.map Grid.ofRows
private theorem box36647_8_gram198_run24_eq : (box36647_8_gram198_run16.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342a4984382a961)) = box36647_8_gram198_run24 := by decide +kernel

private theorem box36647_8_gram198_run : box36647_8_gram197_left.bind (run row36647Orientation.signs 32 0x21a0a120a210a083a342a4984382a961a061821082a982a69276985491548154a9617651804143a885a681a6a465a16521658694956486549154615440513210) = box36647_8_gram198_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x21a0a120a210a083a342a4984382a961a061821082a982a69276985491548154a9617651804143a885a681a6a465a16521658694956486549154615440513210 box36647_8_gram198_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x21a0a120a210a083a342a4984382a961a061821082a982a69276985491548154a9617651804143a885a681a6a465a165 box36647_8_gram198_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x21a0a120a210a083a342a4984382a961a061821082a982a69276985491548154 box36647_8_gram198_run16_eq (box36647_8_gram198_run24_eq)))

def box36647_8_gram198 : Tree 11 := .close 32 0x21a0a120a210a083a342a4984382a961a061821082a982a69276985491548154a9617651804143a885a681a6a465a16521658694956486549154615440513210
private theorem box36647_8_gram198_checked : box36647_8_gram198.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram197_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram198_run (by decide +kernel)

private def box36647_8_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram197_right.bind (run row36647Orientation.signs 2 0x65416154))).map Grid.toRows)
private def box36647_8_gram199_run0 : Option (Grid 11) := box36647_8_gram199_run0Rows.map Grid.ofRows
private theorem box36647_8_gram199_run0_eq : (box36647_8_gram197_right.bind (run row36647Orientation.signs 2 0x65416154)) = box36647_8_gram199_run0 := by decide +kernel

private theorem box36647_8_gram199_run : box36647_8_gram197_right.bind (run row36647Orientation.signs 2 0x65416154) = box36647_8_gram199_run0 :=
  box36647_8_gram199_run0_eq

def box36647_8_gram199 : Tree 11 := .close 2 0x65416154
private theorem box36647_8_gram199_checked : box36647_8_gram199.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram197_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram199_run (by decide +kernel)

def box36647_8_gram197 : Tree 11 := .split 35 0x85a6865450613120321085a68654605250613120321085a66154615260525021312086a48694a96495642154a4526452a05250614251a465216564526152425121a6a2654265 4 6 (-186969385213982) box36647_8_gram198 box36647_8_gram199
private theorem box36647_8_gram197_checked : box36647_8_gram197.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram196_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram197_run box36647_8_gram197_left_eq box36647_8_gram197_right_eq box36647_8_gram198_checked box36647_8_gram199_checked

private def box36647_8_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram196_right.bind (run row36647Orientation.signs 8 0x21a64265619491546152a0524051927642a521a5a465a265956450627652))).map Grid.toRows)
private def box36647_8_gram200_run0 : Option (Grid 11) := box36647_8_gram200_run0Rows.map Grid.ofRows
private theorem box36647_8_gram200_run0_eq : (box36647_8_gram196_right.bind (run row36647Orientation.signs 8 0x21a64265619491546152a0524051927642a521a5a465a265956450627652)) = box36647_8_gram200_run0 := by decide +kernel

private def box36647_8_gram200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram200_run0.bind (run row36647Orientation.signs 7 0x21a64265619491546152a0524051))).map Grid.toRows)
private def box36647_8_gram200_run8 : Option (Grid 11) := box36647_8_gram200_run8Rows.map Grid.ofRows
private theorem box36647_8_gram200_run8_eq : (box36647_8_gram200_run0.bind (run row36647Orientation.signs 7 0x21a64265619491546152a0524051)) = box36647_8_gram200_run8 := by decide +kernel

private theorem box36647_8_gram200_run : box36647_8_gram196_right.bind (run row36647Orientation.signs 15 0x21a64265619491546152a0524051927642a521a5a465a265956450627652) = box36647_8_gram200_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x21a64265619491546152a0524051927642a521a5a465a265956450627652 box36647_8_gram200_run0_eq (box36647_8_gram200_run8_eq)

private def box36647_8_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram200_run8 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram200_left : Option (Grid 11) := box36647_8_gram200_leftRows.map Grid.ofRows
private theorem box36647_8_gram200_left_eq : splitChild? row36647Orientation.signs box36647_8_gram200_run8 0 0 4 6 (-185463671228635) false = box36647_8_gram200_left := by decide +kernel

private def box36647_8_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram200_run8 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram200_right : Option (Grid 11) := box36647_8_gram200_rightRows.map Grid.ofRows
private theorem box36647_8_gram200_right_eq : splitChild? row36647Orientation.signs box36647_8_gram200_run8 0 0 4 6 (-185463671228635) true = box36647_8_gram200_right := by decide +kernel

private def box36647_8_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram200_left.bind (run row36647Orientation.signs 8 0x42a0a460a42040a88054a083a3424081a06143a8a49898548154a392938260528210321085a982a992a698548154a961506140518041502131208210321085a9a1652165806598548154615461526052a961506140515021312086a985a921546152a961425181a921656194a96498549154615285a6a46586949564))).map Grid.toRows)
private def box36647_8_gram201_run0 : Option (Grid 11) := box36647_8_gram201_run0Rows.map Grid.ofRows
private theorem box36647_8_gram201_run0_eq : (box36647_8_gram200_left.bind (run row36647Orientation.signs 8 0x42a0a460a42040a88054a083a3424081a06143a8a49898548154a392938260528210321085a982a992a698548154a961506140518041502131208210321085a9a1652165806598548154615461526052a961506140515021312086a985a921546152a961425181a921656194a96498549154615285a6a46586949564)) = box36647_8_gram201_run0 := by decide +kernel

private def box36647_8_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram201_run0.bind (run row36647Orientation.signs 8 0x42a0a460a42040a88054a083a3424081a06143a8a49898548154a392938260528210321085a982a992a698548154a961506140518041502131208210321085a9a1652165806598548154615461526052a961506140515021312086a985a921546152a961425181a921656194))).map Grid.toRows)
private def box36647_8_gram201_run8 : Option (Grid 11) := box36647_8_gram201_run8Rows.map Grid.ofRows
private theorem box36647_8_gram201_run8_eq : (box36647_8_gram201_run0.bind (run row36647Orientation.signs 8 0x42a0a460a42040a88054a083a3424081a06143a8a49898548154a392938260528210321085a982a992a698548154a961506140518041502131208210321085a9a1652165806598548154615461526052a961506140515021312086a985a921546152a961425181a921656194)) = box36647_8_gram201_run8 := by decide +kernel

private def box36647_8_gram201_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram201_run8.bind (run row36647Orientation.signs 8 0x42a0a460a42040a88054a083a3424081a06143a8a49898548154a392938260528210321085a982a992a698548154a961506140518041502131208210321085a9a1652165806598548154615461526052a961506140515021312086a9))).map Grid.toRows)
private def box36647_8_gram201_run16 : Option (Grid 11) := box36647_8_gram201_run16Rows.map Grid.ofRows
private theorem box36647_8_gram201_run16_eq : (box36647_8_gram201_run8.bind (run row36647Orientation.signs 8 0x42a0a460a42040a88054a083a3424081a06143a8a49898548154a392938260528210321085a982a992a698548154a961506140518041502131208210321085a9a1652165806598548154615461526052a961506140515021312086a9)) = box36647_8_gram201_run16 := by decide +kernel

private def box36647_8_gram201_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram201_run16.bind (run row36647Orientation.signs 8 0x42a0a460a42040a88054a083a3424081a06143a8a49898548154a392938260528210321085a982a992a698548154a961506140518041502131208210321085a9a16521658065985481546154))).map Grid.toRows)
private def box36647_8_gram201_run24 : Option (Grid 11) := box36647_8_gram201_run24Rows.map Grid.ofRows
private theorem box36647_8_gram201_run24_eq : (box36647_8_gram201_run16.bind (run row36647Orientation.signs 8 0x42a0a460a42040a88054a083a3424081a06143a8a49898548154a392938260528210321085a982a992a698548154a961506140518041502131208210321085a9a16521658065985481546154)) = box36647_8_gram201_run24 := by decide +kernel

private def box36647_8_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram201_run24.bind (run row36647Orientation.signs 8 0x42a0a460a42040a88054a083a3424081a06143a8a49898548154a392938260528210321085a982a992a698548154a961506140518041502131208210))).map Grid.toRows)
private def box36647_8_gram201_run32 : Option (Grid 11) := box36647_8_gram201_run32Rows.map Grid.ofRows
private theorem box36647_8_gram201_run32_eq : (box36647_8_gram201_run24.bind (run row36647Orientation.signs 8 0x42a0a460a42040a88054a083a3424081a06143a8a49898548154a392938260528210321085a982a992a698548154a961506140518041502131208210)) = box36647_8_gram201_run32 := by decide +kernel

private def box36647_8_gram201_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram201_run32.bind (run row36647Orientation.signs 8 0x42a0a460a42040a88054a083a3424081a06143a8a49898548154a392938260528210321085a982a992a69854))).map Grid.toRows)
private def box36647_8_gram201_run40 : Option (Grid 11) := box36647_8_gram201_run40Rows.map Grid.ofRows
private theorem box36647_8_gram201_run40_eq : (box36647_8_gram201_run32.bind (run row36647Orientation.signs 8 0x42a0a460a42040a88054a083a3424081a06143a8a49898548154a392938260528210321085a982a992a69854)) = box36647_8_gram201_run40 := by decide +kernel

private def box36647_8_gram201_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram201_run40.bind (run row36647Orientation.signs 8 0x42a0a460a42040a88054a083a3424081a06143a8a49898548154a392))).map Grid.toRows)
private def box36647_8_gram201_run48 : Option (Grid 11) := box36647_8_gram201_run48Rows.map Grid.ofRows
private theorem box36647_8_gram201_run48_eq : (box36647_8_gram201_run40.bind (run row36647Orientation.signs 8 0x42a0a460a42040a88054a083a3424081a06143a8a49898548154a392)) = box36647_8_gram201_run48 := by decide +kernel

private def box36647_8_gram201_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram201_run48.bind (run row36647Orientation.signs 6 0x42a0a460a42040a88054a083))).map Grid.toRows)
private def box36647_8_gram201_run56 : Option (Grid 11) := box36647_8_gram201_run56Rows.map Grid.ofRows
private theorem box36647_8_gram201_run56_eq : (box36647_8_gram201_run48.bind (run row36647Orientation.signs 6 0x42a0a460a42040a88054a083)) = box36647_8_gram201_run56 := by decide +kernel

private theorem box36647_8_gram201_run : box36647_8_gram200_left.bind (run row36647Orientation.signs 62 0x42a0a460a42040a88054a083a3424081a06143a8a49898548154a392938260528210321085a982a992a698548154a961506140518041502131208210321085a9a1652165806598548154615461526052a961506140515021312086a985a921546152a961425181a921656194a96498549154615285a6a46586949564) = box36647_8_gram201_run56 :=
  run_from_eq row36647Orientation.signs 8 54 0x42a0a460a42040a88054a083a3424081a06143a8a49898548154a392938260528210321085a982a992a698548154a961506140518041502131208210321085a9a1652165806598548154615461526052a961506140515021312086a985a921546152a961425181a921656194a96498549154615285a6a46586949564 box36647_8_gram201_run0_eq (run_from_eq row36647Orientation.signs 8 46 0x42a0a460a42040a88054a083a3424081a06143a8a49898548154a392938260528210321085a982a992a698548154a961506140518041502131208210321085a9a1652165806598548154615461526052a961506140515021312086a985a921546152a961425181a921656194 box36647_8_gram201_run8_eq (run_from_eq row36647Orientation.signs 8 38 0x42a0a460a42040a88054a083a3424081a06143a8a49898548154a392938260528210321085a982a992a698548154a961506140518041502131208210321085a9a1652165806598548154615461526052a961506140515021312086a9 box36647_8_gram201_run16_eq (run_from_eq row36647Orientation.signs 8 30 0x42a0a460a42040a88054a083a3424081a06143a8a49898548154a392938260528210321085a982a992a698548154a961506140518041502131208210321085a9a16521658065985481546154 box36647_8_gram201_run24_eq (run_from_eq row36647Orientation.signs 8 22 0x42a0a460a42040a88054a083a3424081a06143a8a49898548154a392938260528210321085a982a992a698548154a961506140518041502131208210 box36647_8_gram201_run32_eq (run_from_eq row36647Orientation.signs 8 14 0x42a0a460a42040a88054a083a3424081a06143a8a49898548154a392938260528210321085a982a992a69854 box36647_8_gram201_run40_eq (run_from_eq row36647Orientation.signs 8 6 0x42a0a460a42040a88054a083a3424081a06143a8a49898548154a392 box36647_8_gram201_run48_eq (box36647_8_gram201_run56_eq)))))))

def box36647_8_gram201 : Tree 11 := .close 62 0x42a0a460a42040a88054a083a3424081a06143a8a49898548154a392938260528210321085a982a992a698548154a961506140518041502131208210321085a9a1652165806598548154615461526052a961506140515021312086a985a921546152a961425181a921656194a96498549154615285a6a46586949564
private theorem box36647_8_gram201_checked : box36647_8_gram201.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram200_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram201_run (by decide +kernel)

private def box36647_8_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram200_right.bind (run row36647Orientation.signs 8 0x941090a840a89854915490548054a083a3424081a961905140518041a021502143a885a681a6a465a16586a486949564915461542154a452645261524251a4654265216561949564))).map Grid.toRows)
private def box36647_8_gram202_run0 : Option (Grid 11) := box36647_8_gram202_run0Rows.map Grid.ofRows
private theorem box36647_8_gram202_run0_eq : (box36647_8_gram200_right.bind (run row36647Orientation.signs 8 0x941090a840a89854915490548054a083a3424081a961905140518041a021502143a885a681a6a465a16586a486949564915461542154a452645261524251a4654265216561949564)) = box36647_8_gram202_run0 := by decide +kernel

private def box36647_8_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram202_run0.bind (run row36647Orientation.signs 8 0x941090a840a89854915490548054a083a3424081a961905140518041a021502143a885a681a6a465a16586a486949564915461542154a452))).map Grid.toRows)
private def box36647_8_gram202_run8 : Option (Grid 11) := box36647_8_gram202_run8Rows.map Grid.ofRows
private theorem box36647_8_gram202_run8_eq : (box36647_8_gram202_run0.bind (run row36647Orientation.signs 8 0x941090a840a89854915490548054a083a3424081a961905140518041a021502143a885a681a6a465a16586a486949564915461542154a452)) = box36647_8_gram202_run8 := by decide +kernel

private def box36647_8_gram202_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram202_run8.bind (run row36647Orientation.signs 8 0x941090a840a89854915490548054a083a3424081a961905140518041a021502143a885a681a6a465))).map Grid.toRows)
private def box36647_8_gram202_run16 : Option (Grid 11) := box36647_8_gram202_run16Rows.map Grid.ofRows
private theorem box36647_8_gram202_run16_eq : (box36647_8_gram202_run8.bind (run row36647Orientation.signs 8 0x941090a840a89854915490548054a083a3424081a961905140518041a021502143a885a681a6a465)) = box36647_8_gram202_run16 := by decide +kernel

private def box36647_8_gram202_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram202_run16.bind (run row36647Orientation.signs 8 0x941090a840a89854915490548054a083a3424081a9619051))).map Grid.toRows)
private def box36647_8_gram202_run24 : Option (Grid 11) := box36647_8_gram202_run24Rows.map Grid.ofRows
private theorem box36647_8_gram202_run24_eq : (box36647_8_gram202_run16.bind (run row36647Orientation.signs 8 0x941090a840a89854915490548054a083a3424081a9619051)) = box36647_8_gram202_run24 := by decide +kernel

private def box36647_8_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram202_run24.bind (run row36647Orientation.signs 4 0x941090a840a89854))).map Grid.toRows)
private def box36647_8_gram202_run32 : Option (Grid 11) := box36647_8_gram202_run32Rows.map Grid.ofRows
private theorem box36647_8_gram202_run32_eq : (box36647_8_gram202_run24.bind (run row36647Orientation.signs 4 0x941090a840a89854)) = box36647_8_gram202_run32 := by decide +kernel

private theorem box36647_8_gram202_run : box36647_8_gram200_right.bind (run row36647Orientation.signs 36 0x941090a840a89854915490548054a083a3424081a961905140518041a021502143a885a681a6a465a16586a486949564915461542154a452645261524251a4654265216561949564) = box36647_8_gram202_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x941090a840a89854915490548054a083a3424081a961905140518041a021502143a885a681a6a465a16586a486949564915461542154a452645261524251a4654265216561949564 box36647_8_gram202_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x941090a840a89854915490548054a083a3424081a961905140518041a021502143a885a681a6a465a16586a486949564915461542154a452 box36647_8_gram202_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x941090a840a89854915490548054a083a3424081a961905140518041a021502143a885a681a6a465 box36647_8_gram202_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x941090a840a89854915490548054a083a3424081a9619051 box36647_8_gram202_run24_eq (box36647_8_gram202_run32_eq))))

def box36647_8_gram202 : Tree 11 := .close 36 0x941090a840a89854915490548054a083a3424081a961905140518041a021502143a885a681a6a465a16586a486949564915461542154a452645261524251a4654265216561949564
private theorem box36647_8_gram202_checked : box36647_8_gram202.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram200_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram202_run (by decide +kernel)

def box36647_8_gram200 : Tree 11 := .split 15 0x21a64265619491546152a0524051927642a521a5a465a265956450627652 4 6 (-185463671228635) box36647_8_gram201 box36647_8_gram202
private theorem box36647_8_gram200_checked : box36647_8_gram200.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram196_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram200_run box36647_8_gram200_left_eq box36647_8_gram200_right_eq box36647_8_gram201_checked box36647_8_gram202_checked

def box36647_8_gram196 : Tree 11 := .split 3 0x619491549564 5 6 (134972278045933) box36647_8_gram197 box36647_8_gram200
private theorem box36647_8_gram196_checked : box36647_8_gram196.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram188_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram196_run box36647_8_gram196_left_eq box36647_8_gram196_right_eq box36647_8_gram197_checked box36647_8_gram200_checked

def box36647_8_gram188 : Tree 11 := .split 2 0x42a6a265 4 5 (33989491680531) box36647_8_gram189 box36647_8_gram196
private theorem box36647_8_gram188_checked : box36647_8_gram188.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram178_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram188_run box36647_8_gram188_left_eq box36647_8_gram188_right_eq box36647_8_gram189_checked box36647_8_gram196_checked

def box36647_8_gram178 : Tree 11 := .split 3 0x9864a4968694 5 6 (122349429750258) box36647_8_gram179 box36647_8_gram188
private theorem box36647_8_gram178_checked : box36647_8_gram178.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram177_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram178_run box36647_8_gram178_left_eq box36647_8_gram178_right_eq box36647_8_gram179_checked box36647_8_gram188_checked

private def box36647_8_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram177_right.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_8_gram203_run0 : Option (Grid 11) := box36647_8_gram203_run0Rows.map Grid.ofRows
private theorem box36647_8_gram203_run0_eq : (box36647_8_gram177_right.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_8_gram203_run0 := by decide +kernel

private theorem box36647_8_gram203_run : box36647_8_gram177_right.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_8_gram203_run0 :=
  box36647_8_gram203_run0_eq

private def box36647_8_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram203_run0 0 0 5 6 (122349429750258) false).map Grid.toRows)
private def box36647_8_gram203_left : Option (Grid 11) := box36647_8_gram203_leftRows.map Grid.ofRows
private theorem box36647_8_gram203_left_eq : splitChild? row36647Orientation.signs box36647_8_gram203_run0 0 0 5 6 (122349429750258) false = box36647_8_gram203_left := by decide +kernel

private def box36647_8_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram203_run0 0 0 5 6 (122349429750258) true).map Grid.toRows)
private def box36647_8_gram203_right : Option (Grid 11) := box36647_8_gram203_rightRows.map Grid.ofRows
private theorem box36647_8_gram203_right_eq : splitChild? row36647Orientation.signs box36647_8_gram203_run0 0 0 5 6 (122349429750258) true = box36647_8_gram203_right := by decide +kernel

private def box36647_8_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram203_left.bind (run row36647Orientation.signs 8 0x80738742704240818061605186415021821081a621a67495a2654265a16586a48694819498649564916461545462645261526542425182a642a621a6a465a265))).map Grid.toRows)
private def box36647_8_gram204_run0 : Option (Grid 11) := box36647_8_gram204_run0Rows.map Grid.ofRows
private theorem box36647_8_gram204_run0_eq : (box36647_8_gram203_left.bind (run row36647Orientation.signs 8 0x80738742704240818061605186415021821081a621a67495a2654265a16586a48694819498649564916461545462645261526542425182a642a621a6a465a265)) = box36647_8_gram204_run0 := by decide +kernel

private def box36647_8_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram204_run0.bind (run row36647Orientation.signs 8 0x80738742704240818061605186415021821081a621a67495a2654265a16586a486948194986495649164615454626452))).map Grid.toRows)
private def box36647_8_gram204_run8 : Option (Grid 11) := box36647_8_gram204_run8Rows.map Grid.ofRows
private theorem box36647_8_gram204_run8_eq : (box36647_8_gram204_run0.bind (run row36647Orientation.signs 8 0x80738742704240818061605186415021821081a621a67495a2654265a16586a486948194986495649164615454626452)) = box36647_8_gram204_run8 := by decide +kernel

private def box36647_8_gram204_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram204_run8.bind (run row36647Orientation.signs 8 0x80738742704240818061605186415021821081a621a67495a2654265a16586a4))).map Grid.toRows)
private def box36647_8_gram204_run16 : Option (Grid 11) := box36647_8_gram204_run16Rows.map Grid.ofRows
private theorem box36647_8_gram204_run16_eq : (box36647_8_gram204_run8.bind (run row36647Orientation.signs 8 0x80738742704240818061605186415021821081a621a67495a2654265a16586a4)) = box36647_8_gram204_run16 := by decide +kernel

private def box36647_8_gram204_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram204_run16.bind (run row36647Orientation.signs 8 0x80738742704240818061605186415021))).map Grid.toRows)
private def box36647_8_gram204_run24 : Option (Grid 11) := box36647_8_gram204_run24Rows.map Grid.ofRows
private theorem box36647_8_gram204_run24_eq : (box36647_8_gram204_run16.bind (run row36647Orientation.signs 8 0x80738742704240818061605186415021)) = box36647_8_gram204_run24 := by decide +kernel

private theorem box36647_8_gram204_run : box36647_8_gram203_left.bind (run row36647Orientation.signs 32 0x80738742704240818061605186415021821081a621a67495a2654265a16586a48694819498649564916461545462645261526542425182a642a621a6a465a265) = box36647_8_gram204_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x80738742704240818061605186415021821081a621a67495a2654265a16586a48694819498649564916461545462645261526542425182a642a621a6a465a265 box36647_8_gram204_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x80738742704240818061605186415021821081a621a67495a2654265a16586a486948194986495649164615454626452 box36647_8_gram204_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x80738742704240818061605186415021821081a621a67495a2654265a16586a4 box36647_8_gram204_run16_eq (box36647_8_gram204_run24_eq)))

def box36647_8_gram204 : Tree 11 := .close 32 0x80738742704240818061605186415021821081a621a67495a2654265a16586a48694819498649564916461545462645261526542425182a642a621a6a465a265
private theorem box36647_8_gram204_checked : box36647_8_gram204.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram203_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram204_run (by decide +kernel)

private def box36647_8_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram203_right.bind (run row36647Orientation.signs 8 0x654161545462654242514265216561949154645261526542425121a66194956464526152425121a642656194915442a6a2659564))).map Grid.toRows)
private def box36647_8_gram205_run0 : Option (Grid 11) := box36647_8_gram205_run0Rows.map Grid.ofRows
private theorem box36647_8_gram205_run0_eq : (box36647_8_gram203_right.bind (run row36647Orientation.signs 8 0x654161545462654242514265216561949154645261526542425121a66194956464526152425121a642656194915442a6a2659564)) = box36647_8_gram205_run0 := by decide +kernel

private def box36647_8_gram205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram205_run0.bind (run row36647Orientation.signs 8 0x654161545462654242514265216561949154645261526542425121a66194956464526152))).map Grid.toRows)
private def box36647_8_gram205_run8 : Option (Grid 11) := box36647_8_gram205_run8Rows.map Grid.ofRows
private theorem box36647_8_gram205_run8_eq : (box36647_8_gram205_run0.bind (run row36647Orientation.signs 8 0x654161545462654242514265216561949154645261526542425121a66194956464526152)) = box36647_8_gram205_run8 := by decide +kernel

private def box36647_8_gram205_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram205_run8.bind (run row36647Orientation.signs 8 0x6541615454626542425142652165619491546452))).map Grid.toRows)
private def box36647_8_gram205_run16 : Option (Grid 11) := box36647_8_gram205_run16Rows.map Grid.ofRows
private theorem box36647_8_gram205_run16_eq : (box36647_8_gram205_run8.bind (run row36647Orientation.signs 8 0x6541615454626542425142652165619491546452)) = box36647_8_gram205_run16 := by decide +kernel

private def box36647_8_gram205_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram205_run16.bind (run row36647Orientation.signs 2 0x65416154))).map Grid.toRows)
private def box36647_8_gram205_run24 : Option (Grid 11) := box36647_8_gram205_run24Rows.map Grid.ofRows
private theorem box36647_8_gram205_run24_eq : (box36647_8_gram205_run16.bind (run row36647Orientation.signs 2 0x65416154)) = box36647_8_gram205_run24 := by decide +kernel

private theorem box36647_8_gram205_run : box36647_8_gram203_right.bind (run row36647Orientation.signs 26 0x654161545462654242514265216561949154645261526542425121a66194956464526152425121a642656194915442a6a2659564) = box36647_8_gram205_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x654161545462654242514265216561949154645261526542425121a66194956464526152425121a642656194915442a6a2659564 box36647_8_gram205_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x654161545462654242514265216561949154645261526542425121a66194956464526152 box36647_8_gram205_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x6541615454626542425142652165619491546452 box36647_8_gram205_run16_eq (box36647_8_gram205_run24_eq)))

def box36647_8_gram205 : Tree 11 := .close 26 0x654161545462654242514265216561949154645261526542425121a66194956464526152425121a642656194915442a6a2659564
private theorem box36647_8_gram205_checked : box36647_8_gram205.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram203_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram205_run (by decide +kernel)

def box36647_8_gram203 : Tree 11 := .split 3 0x619491549564 5 6 (122349429750258) box36647_8_gram204 box36647_8_gram205
private theorem box36647_8_gram203_checked : box36647_8_gram203.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram177_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram203_run box36647_8_gram203_left_eq box36647_8_gram203_right_eq box36647_8_gram204_checked box36647_8_gram205_checked

def box36647_8_gram177 : Tree 11 := .split 0 0x0 4 6 (-172840822932960) box36647_8_gram178 box36647_8_gram203
theorem box36647_8_gram177_checked : box36647_8_gram177.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram145_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram177_run box36647_8_gram177_left_eq box36647_8_gram177_right_eq box36647_8_gram178_checked box36647_8_gram203_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
