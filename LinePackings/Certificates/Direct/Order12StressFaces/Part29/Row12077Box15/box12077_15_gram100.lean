module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box15.Bounds

/-! # Gram checks for row 12077 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_15_gram100_run : box12077_15_gram0_right.bind (run row12077Orientation.signs 0 0x0) = box12077_15_gram0_right :=
  run_from_zero row12077Orientation.signs 0 box12077_15_gram0_right

private def box12077_15_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram0_right 0 0 8 10 (-108318191478390) false).map Grid.toRows)
private def box12077_15_gram100_left : Option (Grid 12) := box12077_15_gram100_leftRows.map Grid.ofRows
private theorem box12077_15_gram100_left_eq : splitChild? row12077Orientation.signs box12077_15_gram0_right 0 0 8 10 (-108318191478390) false = box12077_15_gram100_left := by decide +kernel

private def box12077_15_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram0_right 0 0 8 10 (-108318191478390) true).map Grid.toRows)
private def box12077_15_gram100_right : Option (Grid 12) := box12077_15_gram100_rightRows.map Grid.ofRows
private theorem box12077_15_gram100_right_eq : splitChild? row12077Orientation.signs box12077_15_gram0_right 0 0 8 10 (-108318191478390) true = box12077_15_gram100_right := by decide +kernel

private def box12077_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram100_left.bind (run row12077Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12077_15_gram101_run0 : Option (Grid 12) := box12077_15_gram101_run0Rows.map Grid.ofRows
private theorem box12077_15_gram101_run0_eq : (box12077_15_gram100_left.bind (run row12077Orientation.signs 1 0xa285)) = box12077_15_gram101_run0 := by decide +kernel

private theorem box12077_15_gram101_run : box12077_15_gram100_left.bind (run row12077Orientation.signs 1 0xa285) = box12077_15_gram101_run0 :=
  box12077_15_gram101_run0_eq

private def box12077_15_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram101_run0 0 0 10 11 (-74831993377562) false).map Grid.toRows)
private def box12077_15_gram101_left : Option (Grid 12) := box12077_15_gram101_leftRows.map Grid.ofRows
private theorem box12077_15_gram101_left_eq : splitChild? row12077Orientation.signs box12077_15_gram101_run0 0 0 10 11 (-74831993377562) false = box12077_15_gram101_left := by decide +kernel

private def box12077_15_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram101_run0 0 0 10 11 (-74831993377562) true).map Grid.toRows)
private def box12077_15_gram101_right : Option (Grid 12) := box12077_15_gram101_rightRows.map Grid.ofRows
private theorem box12077_15_gram101_right_eq : splitChild? row12077Orientation.signs box12077_15_gram101_run0 0 0 10 11 (-74831993377562) true = box12077_15_gram101_right := by decide +kernel

private def box12077_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram101_left.bind (run row12077Orientation.signs 8 0x82b6a6b9b2a9a9b8a8b982b9b2a9a9b8))).map Grid.toRows)
private def box12077_15_gram102_run0 : Option (Grid 12) := box12077_15_gram102_run0Rows.map Grid.ofRows
private theorem box12077_15_gram102_run0_eq : (box12077_15_gram101_left.bind (run row12077Orientation.signs 8 0x82b6a6b9b2a9a9b8a8b982b9b2a9a9b8)) = box12077_15_gram102_run0 := by decide +kernel

private theorem box12077_15_gram102_run : box12077_15_gram101_left.bind (run row12077Orientation.signs 8 0x82b6a6b9b2a9a9b8a8b982b9b2a9a9b8) = box12077_15_gram102_run0 :=
  box12077_15_gram102_run0_eq

private def box12077_15_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram102_run0 0 0 8 10 (-145308685872727) false).map Grid.toRows)
private def box12077_15_gram102_left : Option (Grid 12) := box12077_15_gram102_leftRows.map Grid.ofRows
private theorem box12077_15_gram102_left_eq : splitChild? row12077Orientation.signs box12077_15_gram102_run0 0 0 8 10 (-145308685872727) false = box12077_15_gram102_left := by decide +kernel

private def box12077_15_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram102_run0 0 0 8 10 (-145308685872727) true).map Grid.toRows)
private def box12077_15_gram102_right : Option (Grid 12) := box12077_15_gram102_rightRows.map Grid.ofRows
private theorem box12077_15_gram102_right_eq : splitChild? row12077Orientation.signs box12077_15_gram102_run0 0 0 8 10 (-145308685872727) true = box12077_15_gram102_right := by decide +kernel

private def box12077_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram102_left.bind (run row12077Orientation.signs 7 0xb9a6a685a6b9a9b865a8a6856582))).map Grid.toRows)
private def box12077_15_gram103_run0 : Option (Grid 12) := box12077_15_gram103_run0Rows.map Grid.ofRows
private theorem box12077_15_gram103_run0_eq : (box12077_15_gram102_left.bind (run row12077Orientation.signs 7 0xb9a6a685a6b9a9b865a8a6856582)) = box12077_15_gram103_run0 := by decide +kernel

private theorem box12077_15_gram103_run : box12077_15_gram102_left.bind (run row12077Orientation.signs 7 0xb9a6a685a6b9a9b865a8a6856582) = box12077_15_gram103_run0 :=
  box12077_15_gram103_run0_eq

def box12077_15_gram103 : Tree 12 := .close 7 0xb9a6a685a6b9a9b865a8a6856582
private theorem box12077_15_gram103_checked : box12077_15_gram103.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram102_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram103_run (by decide +kernel)

private def box12077_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram102_right.bind (run row12077Orientation.signs 4 0xb8a6ba86a6856582))).map Grid.toRows)
private def box12077_15_gram104_run0 : Option (Grid 12) := box12077_15_gram104_run0Rows.map Grid.ofRows
private theorem box12077_15_gram104_run0_eq : (box12077_15_gram102_right.bind (run row12077Orientation.signs 4 0xb8a6ba86a6856582)) = box12077_15_gram104_run0 := by decide +kernel

private theorem box12077_15_gram104_run : box12077_15_gram102_right.bind (run row12077Orientation.signs 4 0xb8a6ba86a6856582) = box12077_15_gram104_run0 :=
  box12077_15_gram104_run0_eq

def box12077_15_gram104 : Tree 12 := .close 4 0xb8a6ba86a6856582
private theorem box12077_15_gram104_checked : box12077_15_gram104.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram102_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram104_run (by decide +kernel)

def box12077_15_gram102 : Tree 12 := .split 8 0x82b6a6b9b2a9a9b8a8b982b9b2a9a9b8 8 10 (-145308685872727) box12077_15_gram103 box12077_15_gram104
private theorem box12077_15_gram102_checked : box12077_15_gram102.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram101_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram102_run box12077_15_gram102_left_eq box12077_15_gram102_right_eq box12077_15_gram103_checked box12077_15_gram104_checked

private def box12077_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram101_right.bind (run row12077Orientation.signs 7 0xa6856582a8b9a6b982b9b2a9a9b8))).map Grid.toRows)
private def box12077_15_gram105_run0 : Option (Grid 12) := box12077_15_gram105_run0Rows.map Grid.ofRows
private theorem box12077_15_gram105_run0_eq : (box12077_15_gram101_right.bind (run row12077Orientation.signs 7 0xa6856582a8b9a6b982b9b2a9a9b8)) = box12077_15_gram105_run0 := by decide +kernel

private theorem box12077_15_gram105_run : box12077_15_gram101_right.bind (run row12077Orientation.signs 7 0xa6856582a8b9a6b982b9b2a9a9b8) = box12077_15_gram105_run0 :=
  box12077_15_gram105_run0_eq

def box12077_15_gram105 : Tree 12 := .close 7 0xa6856582a8b9a6b982b9b2a9a9b8
private theorem box12077_15_gram105_checked : box12077_15_gram105.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram101_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram105_run (by decide +kernel)

def box12077_15_gram101 : Tree 12 := .split 1 0xa285 10 11 (-74831993377562) box12077_15_gram102 box12077_15_gram105
private theorem box12077_15_gram101_checked : box12077_15_gram101.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram100_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram101_run box12077_15_gram101_left_eq box12077_15_gram101_right_eq box12077_15_gram102_checked box12077_15_gram105_checked

private theorem box12077_15_gram106_run : box12077_15_gram100_right.bind (run row12077Orientation.signs 0 0x0) = box12077_15_gram100_right :=
  run_from_zero row12077Orientation.signs 0 box12077_15_gram100_right

private def box12077_15_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram100_right 0 0 10 11 (-74831993377562) false).map Grid.toRows)
private def box12077_15_gram106_left : Option (Grid 12) := box12077_15_gram106_leftRows.map Grid.ofRows
private theorem box12077_15_gram106_left_eq : splitChild? row12077Orientation.signs box12077_15_gram100_right 0 0 10 11 (-74831993377562) false = box12077_15_gram106_left := by decide +kernel

private def box12077_15_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram100_right 0 0 10 11 (-74831993377562) true).map Grid.toRows)
private def box12077_15_gram106_right : Option (Grid 12) := box12077_15_gram106_rightRows.map Grid.ofRows
private theorem box12077_15_gram106_right_eq : splitChild? row12077Orientation.signs box12077_15_gram100_right 0 0 10 11 (-74831993377562) true = box12077_15_gram106_right := by decide +kernel

private def box12077_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram106_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_15_gram107_run0 : Option (Grid 12) := box12077_15_gram107_run0Rows.map Grid.ofRows
private theorem box12077_15_gram107_run0_eq : (box12077_15_gram106_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_15_gram107_run0 := by decide +kernel

private theorem box12077_15_gram107_run : box12077_15_gram106_left.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_15_gram107_run0 :=
  box12077_15_gram107_run0_eq

private def box12077_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram107_run0 0 0 8 10 (-69097281715996) false).map Grid.toRows)
private def box12077_15_gram107_left : Option (Grid 12) := box12077_15_gram107_leftRows.map Grid.ofRows
private theorem box12077_15_gram107_left_eq : splitChild? row12077Orientation.signs box12077_15_gram107_run0 0 0 8 10 (-69097281715996) false = box12077_15_gram107_left := by decide +kernel

private def box12077_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram107_run0 0 0 8 10 (-69097281715996) true).map Grid.toRows)
private def box12077_15_gram107_right : Option (Grid 12) := box12077_15_gram107_rightRows.map Grid.ofRows
private theorem box12077_15_gram107_right_eq : splitChild? row12077Orientation.signs box12077_15_gram107_run0 0 0 8 10 (-69097281715996) true = box12077_15_gram107_right := by decide +kernel

private def box12077_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram107_left.bind (run row12077Orientation.signs 10 0x52b8b5a8b2a8a8b6a685658282a6a6b8a685a285))).map Grid.toRows)
private def box12077_15_gram108_run0 : Option (Grid 12) := box12077_15_gram108_run0Rows.map Grid.ofRows
private theorem box12077_15_gram108_run0_eq : (box12077_15_gram107_left.bind (run row12077Orientation.signs 10 0x52b8b5a8b2a8a8b6a685658282a6a6b8a685a285)) = box12077_15_gram108_run0 := by decide +kernel

private theorem box12077_15_gram108_run : box12077_15_gram107_left.bind (run row12077Orientation.signs 10 0x52b8b5a8b2a8a8b6a685658282a6a6b8a685a285) = box12077_15_gram108_run0 :=
  box12077_15_gram108_run0_eq

def box12077_15_gram108 : Tree 12 := .close 10 0x52b8b5a8b2a8a8b6a685658282a6a6b8a685a285
private theorem box12077_15_gram108_checked : box12077_15_gram108.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram107_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram108_run (by decide +kernel)

private def box12077_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram107_right.bind (run row12077Orientation.signs 1 0xa085))).map Grid.toRows)
private def box12077_15_gram109_run0 : Option (Grid 12) := box12077_15_gram109_run0Rows.map Grid.ofRows
private theorem box12077_15_gram109_run0_eq : (box12077_15_gram107_right.bind (run row12077Orientation.signs 1 0xa085)) = box12077_15_gram109_run0 := by decide +kernel

private theorem box12077_15_gram109_run : box12077_15_gram107_right.bind (run row12077Orientation.signs 1 0xa085) = box12077_15_gram109_run0 :=
  box12077_15_gram109_run0_eq

private def box12077_15_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram109_run0 0 0 10 11 (-97309804089542) false).map Grid.toRows)
private def box12077_15_gram109_left : Option (Grid 12) := box12077_15_gram109_leftRows.map Grid.ofRows
private theorem box12077_15_gram109_left_eq : splitChild? row12077Orientation.signs box12077_15_gram109_run0 0 0 10 11 (-97309804089542) false = box12077_15_gram109_left := by decide +kernel

private def box12077_15_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram109_run0 0 0 10 11 (-97309804089542) true).map Grid.toRows)
private def box12077_15_gram109_right : Option (Grid 12) := box12077_15_gram109_rightRows.map Grid.ofRows
private theorem box12077_15_gram109_right_eq : splitChild? row12077Orientation.signs box12077_15_gram109_run0 0 0 10 11 (-97309804089542) true = box12077_15_gram109_right := by decide +kernel

private def box12077_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram109_left.bind (run row12077Orientation.signs 5 0x65b9b5a775a887baa6b8))).map Grid.toRows)
private def box12077_15_gram110_run0 : Option (Grid 12) := box12077_15_gram110_run0Rows.map Grid.ofRows
private theorem box12077_15_gram110_run0_eq : (box12077_15_gram109_left.bind (run row12077Orientation.signs 5 0x65b9b5a775a887baa6b8)) = box12077_15_gram110_run0 := by decide +kernel

private theorem box12077_15_gram110_run : box12077_15_gram109_left.bind (run row12077Orientation.signs 5 0x65b9b5a775a887baa6b8) = box12077_15_gram110_run0 :=
  box12077_15_gram110_run0_eq

private def box12077_15_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram110_run0 0 0 8 10 (-49486826834799) false).map Grid.toRows)
private def box12077_15_gram110_left : Option (Grid 12) := box12077_15_gram110_leftRows.map Grid.ofRows
private theorem box12077_15_gram110_left_eq : splitChild? row12077Orientation.signs box12077_15_gram110_run0 0 0 8 10 (-49486826834799) false = box12077_15_gram110_left := by decide +kernel

private def box12077_15_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram110_run0 0 0 8 10 (-49486826834799) true).map Grid.toRows)
private def box12077_15_gram110_right : Option (Grid 12) := box12077_15_gram110_rightRows.map Grid.ofRows
private theorem box12077_15_gram110_right_eq : splitChild? row12077Orientation.signs box12077_15_gram110_run0 0 0 8 10 (-49486826834799) true = box12077_15_gram110_right := by decide +kernel

private def box12077_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram110_left.bind (run row12077Orientation.signs 32 0xb1a9a9b891b8b1a781a7a986a8b5ba85a685b1a491a4a194a18391728172213097ba87bab4a9b5a8a3b792b682b672b687a6a986b286a8b572a5b2958295a2653260b13075ba95b865b8b5a8b3a863a8b0a860a8a3b7b5a7b586a685a08365b876a875a8b3a8b5a7a38787a6a286a37687baa9b8a6b876a875a8a685))).map Grid.toRows)
private def box12077_15_gram111_run0 : Option (Grid 12) := box12077_15_gram111_run0Rows.map Grid.ofRows
private theorem box12077_15_gram111_run0_eq : (box12077_15_gram110_left.bind (run row12077Orientation.signs 32 0xb1a9a9b891b8b1a781a7a986a8b5ba85a685b1a491a4a194a18391728172213097ba87bab4a9b5a8a3b792b682b672b687a6a986b286a8b572a5b2958295a2653260b13075ba95b865b8b5a8b3a863a8b0a860a8a3b7b5a7b586a685a08365b876a875a8b3a8b5a7a38787a6a286a37687baa9b8a6b876a875a8a685)) = box12077_15_gram111_run0 := by decide +kernel

private def box12077_15_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram111_run0.bind (run row12077Orientation.signs 30 0xb1a9a9b891b8b1a781a7a986a8b5ba85a685b1a491a4a194a18391728172213097ba87bab4a9b5a8a3b792b682b672b687a6a986b286a8b572a5b295))).map Grid.toRows)
private def box12077_15_gram111_run32 : Option (Grid 12) := box12077_15_gram111_run32Rows.map Grid.ofRows
private theorem box12077_15_gram111_run32_eq : (box12077_15_gram111_run0.bind (run row12077Orientation.signs 30 0xb1a9a9b891b8b1a781a7a986a8b5ba85a685b1a491a4a194a18391728172213097ba87bab4a9b5a8a3b792b682b672b687a6a986b286a8b572a5b295)) = box12077_15_gram111_run32 := by decide +kernel

private theorem box12077_15_gram111_run : box12077_15_gram110_left.bind (run row12077Orientation.signs 62 0xb1a9a9b891b8b1a781a7a986a8b5ba85a685b1a491a4a194a18391728172213097ba87bab4a9b5a8a3b792b682b672b687a6a986b286a8b572a5b2958295a2653260b13075ba95b865b8b5a8b3a863a8b0a860a8a3b7b5a7b586a685a08365b876a875a8b3a8b5a7a38787a6a286a37687baa9b8a6b876a875a8a685) = box12077_15_gram111_run32 :=
  run_from_eq row12077Orientation.signs 32 30 0xb1a9a9b891b8b1a781a7a986a8b5ba85a685b1a491a4a194a18391728172213097ba87bab4a9b5a8a3b792b682b672b687a6a986b286a8b572a5b2958295a2653260b13075ba95b865b8b5a8b3a863a8b0a860a8a3b7b5a7b586a685a08365b876a875a8b3a8b5a7a38787a6a286a37687baa9b8a6b876a875a8a685 box12077_15_gram111_run0_eq (box12077_15_gram111_run32_eq)

def box12077_15_gram111 : Tree 12 := .close 62 0xb1a9a9b891b8b1a781a7a986a8b5ba85a685b1a491a4a194a18391728172213097ba87bab4a9b5a8a3b792b682b672b687a6a986b286a8b572a5b2958295a2653260b13075ba95b865b8b5a8b3a863a8b0a860a8a3b7b5a7b586a685a08365b876a875a8b3a8b5a7a38787a6a286a37687baa9b8a6b876a875a8a685
private theorem box12077_15_gram111_checked : box12077_15_gram111.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram110_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram111_run (by decide +kernel)

private def box12077_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram110_right.bind (run row12077Orientation.signs 32 0xa1b991b8b1a7b1a491a4a194a1839132213081ba93b8b3a8a3b7b1a792b63295a194b2639132b130213093b8b3a8b0a8a3b7b286b27632958265a083917265b893b876a8b3a853a8b5a7a38787a6a37672a597ba87ba75bab4a9a9b8a6b876a875a8a286))).map Grid.toRows)
private def box12077_15_gram112_run0 : Option (Grid 12) := box12077_15_gram112_run0Rows.map Grid.ofRows
private theorem box12077_15_gram112_run0_eq : (box12077_15_gram110_right.bind (run row12077Orientation.signs 32 0xa1b991b8b1a7b1a491a4a194a1839132213081ba93b8b3a8a3b7b1a792b63295a194b2639132b130213093b8b3a8b0a8a3b7b286b27632958265a083917265b893b876a8b3a853a8b5a7a38787a6a37672a597ba87ba75bab4a9a9b8a6b876a875a8a286)) = box12077_15_gram112_run0 := by decide +kernel

private def box12077_15_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram112_run0.bind (run row12077Orientation.signs 18 0xa1b991b8b1a7b1a491a4a194a1839132213081ba93b8b3a8a3b7b1a792b63295a194b263))).map Grid.toRows)
private def box12077_15_gram112_run32 : Option (Grid 12) := box12077_15_gram112_run32Rows.map Grid.ofRows
private theorem box12077_15_gram112_run32_eq : (box12077_15_gram112_run0.bind (run row12077Orientation.signs 18 0xa1b991b8b1a7b1a491a4a194a1839132213081ba93b8b3a8a3b7b1a792b63295a194b263)) = box12077_15_gram112_run32 := by decide +kernel

private theorem box12077_15_gram112_run : box12077_15_gram110_right.bind (run row12077Orientation.signs 50 0xa1b991b8b1a7b1a491a4a194a1839132213081ba93b8b3a8a3b7b1a792b63295a194b2639132b130213093b8b3a8b0a8a3b7b286b27632958265a083917265b893b876a8b3a853a8b5a7a38787a6a37672a597ba87ba75bab4a9a9b8a6b876a875a8a286) = box12077_15_gram112_run32 :=
  run_from_eq row12077Orientation.signs 32 18 0xa1b991b8b1a7b1a491a4a194a1839132213081ba93b8b3a8a3b7b1a792b63295a194b2639132b130213093b8b3a8b0a8a3b7b286b27632958265a083917265b893b876a8b3a853a8b5a7a38787a6a37672a597ba87ba75bab4a9a9b8a6b876a875a8a286 box12077_15_gram112_run0_eq (box12077_15_gram112_run32_eq)

def box12077_15_gram112 : Tree 12 := .close 50 0xa1b991b8b1a7b1a491a4a194a1839132213081ba93b8b3a8a3b7b1a792b63295a194b2639132b130213093b8b3a8b0a8a3b7b286b27632958265a083917265b893b876a8b3a853a8b5a7a38787a6a37672a597ba87ba75bab4a9a9b8a6b876a875a8a286
private theorem box12077_15_gram112_checked : box12077_15_gram112.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram110_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram112_run (by decide +kernel)

def box12077_15_gram110 : Tree 12 := .split 5 0x65b9b5a775a887baa6b8 8 10 (-49486826834799) box12077_15_gram111 box12077_15_gram112
private theorem box12077_15_gram110_checked : box12077_15_gram110.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram109_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram110_run box12077_15_gram110_left_eq box12077_15_gram110_right_eq box12077_15_gram111_checked box12077_15_gram112_checked

private def box12077_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram109_right.bind (run row12077Orientation.signs 8 0x65b9b5a775a8a37697ba87baa9b8a6b8))).map Grid.toRows)
private def box12077_15_gram113_run0 : Option (Grid 12) := box12077_15_gram113_run0Rows.map Grid.ofRows
private theorem box12077_15_gram113_run0_eq : (box12077_15_gram109_right.bind (run row12077Orientation.signs 8 0x65b9b5a775a8a37697ba87baa9b8a6b8)) = box12077_15_gram113_run0 := by decide +kernel

private theorem box12077_15_gram113_run : box12077_15_gram109_right.bind (run row12077Orientation.signs 8 0x65b9b5a775a8a37697ba87baa9b8a6b8) = box12077_15_gram113_run0 :=
  box12077_15_gram113_run0_eq

private def box12077_15_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram113_run0 0 0 8 10 (-49486826834799) false).map Grid.toRows)
private def box12077_15_gram113_left : Option (Grid 12) := box12077_15_gram113_leftRows.map Grid.ofRows
private theorem box12077_15_gram113_left_eq : splitChild? row12077Orientation.signs box12077_15_gram113_run0 0 0 8 10 (-49486826834799) false = box12077_15_gram113_left := by decide +kernel

private def box12077_15_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram113_run0 0 0 8 10 (-49486826834799) true).map Grid.toRows)
private def box12077_15_gram113_right : Option (Grid 12) := box12077_15_gram113_rightRows.map Grid.ofRows
private theorem box12077_15_gram113_right_eq : splitChild? row12077Orientation.signs box12077_15_gram113_run0 0 0 8 10 (-49486826834799) true = box12077_15_gram113_right := by decide +kernel

private def box12077_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram113_left.bind (run row12077Orientation.signs 7 0x75ba75b995b8b5a875a8a8b6a685))).map Grid.toRows)
private def box12077_15_gram114_run0 : Option (Grid 12) := box12077_15_gram114_run0Rows.map Grid.ofRows
private theorem box12077_15_gram114_run0_eq : (box12077_15_gram113_left.bind (run row12077Orientation.signs 7 0x75ba75b995b8b5a875a8a8b6a685)) = box12077_15_gram114_run0 := by decide +kernel

private theorem box12077_15_gram114_run : box12077_15_gram113_left.bind (run row12077Orientation.signs 7 0x75ba75b995b8b5a875a8a8b6a685) = box12077_15_gram114_run0 :=
  box12077_15_gram114_run0_eq

def box12077_15_gram114 : Tree 12 := .close 7 0x75ba75b995b8b5a875a8a8b6a685
private theorem box12077_15_gram114_checked : box12077_15_gram114.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram113_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram114_run (by decide +kernel)

private def box12077_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram113_right.bind (run row12077Orientation.signs 32 0x3295958080a6905460324031431032954095509240319580431090b680a6905450929172603240312130431097b672a532954095905472635092403195806320431076b960a897b6a286829540959054a08340319580431076b997b690b64095905450624031431076b960a897b690b680a640959054a08350626032403143ba76b965b860a8b5a797b690b680a6b3763295a083603254ba93b876a875a8b3a853a860a8a387b586a37682a5329597ba87bab4a9a9b8a6b893b8a0b865a8b3a853a8b0a8a387a286a083))).map Grid.toRows)
private def box12077_15_gram115_run0 : Option (Grid 12) := box12077_15_gram115_run0Rows.map Grid.ofRows
private theorem box12077_15_gram115_run0_eq : (box12077_15_gram113_right.bind (run row12077Orientation.signs 32 0x3295958080a6905460324031431032954095509240319580431090b680a6905450929172603240312130431097b672a532954095905472635092403195806320431076b960a897b6a286829540959054a08340319580431076b997b690b64095905450624031431076b960a897b690b680a640959054a08350626032403143ba76b965b860a8b5a797b690b680a6b3763295a083603254ba93b876a875a8b3a853a860a8a387b586a37682a5329597ba87bab4a9a9b8a6b893b8a0b865a8b3a853a8b0a8a387a286a083)) = box12077_15_gram115_run0 := by decide +kernel

private def box12077_15_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram115_run0.bind (run row12077Orientation.signs 32 0x3295958080a6905460324031431032954095509240319580431090b680a6905450929172603240312130431097b672a532954095905472635092403195806320431076b960a897b6a286829540959054a08340319580431076b997b690b64095905450624031431076b960a897b690b680a640959054a08350626032403143ba76b965b860a8b5a797b6))).map Grid.toRows)
private def box12077_15_gram115_run32 : Option (Grid 12) := box12077_15_gram115_run32Rows.map Grid.ofRows
private theorem box12077_15_gram115_run32_eq : (box12077_15_gram115_run0.bind (run row12077Orientation.signs 32 0x3295958080a6905460324031431032954095509240319580431090b680a6905450929172603240312130431097b672a532954095905472635092403195806320431076b960a897b6a286829540959054a08340319580431076b997b690b64095905450624031431076b960a897b690b680a640959054a08350626032403143ba76b965b860a8b5a797b6)) = box12077_15_gram115_run32 := by decide +kernel

private def box12077_15_gram115_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram115_run32.bind (run row12077Orientation.signs 32 0x3295958080a6905460324031431032954095509240319580431090b680a6905450929172603240312130431097b672a532954095905472635092403195806320431076b960a897b6a286))).map Grid.toRows)
private def box12077_15_gram115_run64 : Option (Grid 12) := box12077_15_gram115_run64Rows.map Grid.ofRows
private theorem box12077_15_gram115_run64_eq : (box12077_15_gram115_run32.bind (run row12077Orientation.signs 32 0x3295958080a6905460324031431032954095509240319580431090b680a6905450929172603240312130431097b672a532954095905472635092403195806320431076b960a897b6a286)) = box12077_15_gram115_run64 := by decide +kernel

private def box12077_15_gram115_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram115_run64.bind (run row12077Orientation.signs 5 0x3295958080a690546032))).map Grid.toRows)
private def box12077_15_gram115_run96 : Option (Grid 12) := box12077_15_gram115_run96Rows.map Grid.ofRows
private theorem box12077_15_gram115_run96_eq : (box12077_15_gram115_run64.bind (run row12077Orientation.signs 5 0x3295958080a690546032)) = box12077_15_gram115_run96 := by decide +kernel

private theorem box12077_15_gram115_run : box12077_15_gram113_right.bind (run row12077Orientation.signs 101 0x3295958080a6905460324031431032954095509240319580431090b680a6905450929172603240312130431097b672a532954095905472635092403195806320431076b960a897b6a286829540959054a08340319580431076b997b690b64095905450624031431076b960a897b690b680a640959054a08350626032403143ba76b965b860a8b5a797b690b680a6b3763295a083603254ba93b876a875a8b3a853a860a8a387b586a37682a5329597ba87bab4a9a9b8a6b893b8a0b865a8b3a853a8b0a8a387a286a083) = box12077_15_gram115_run96 :=
  run_from_eq row12077Orientation.signs 32 69 0x3295958080a6905460324031431032954095509240319580431090b680a6905450929172603240312130431097b672a532954095905472635092403195806320431076b960a897b6a286829540959054a08340319580431076b997b690b64095905450624031431076b960a897b690b680a640959054a08350626032403143ba76b965b860a8b5a797b690b680a6b3763295a083603254ba93b876a875a8b3a853a860a8a387b586a37682a5329597ba87bab4a9a9b8a6b893b8a0b865a8b3a853a8b0a8a387a286a083 box12077_15_gram115_run0_eq (run_from_eq row12077Orientation.signs 32 37 0x3295958080a6905460324031431032954095509240319580431090b680a6905450929172603240312130431097b672a532954095905472635092403195806320431076b960a897b6a286829540959054a08340319580431076b997b690b64095905450624031431076b960a897b690b680a640959054a08350626032403143ba76b965b860a8b5a797b6 box12077_15_gram115_run32_eq (run_from_eq row12077Orientation.signs 32 5 0x3295958080a6905460324031431032954095509240319580431090b680a6905450929172603240312130431097b672a532954095905472635092403195806320431076b960a897b6a286 box12077_15_gram115_run64_eq (box12077_15_gram115_run96_eq)))

private def box12077_15_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram115_run96 0 0 10 11 (-86070898733552) false).map Grid.toRows)
private def box12077_15_gram115_left : Option (Grid 12) := box12077_15_gram115_leftRows.map Grid.ofRows
private theorem box12077_15_gram115_left_eq : splitChild? row12077Orientation.signs box12077_15_gram115_run96 0 0 10 11 (-86070898733552) false = box12077_15_gram115_left := by decide +kernel

private def box12077_15_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram115_run96 0 0 10 11 (-86070898733552) true).map Grid.toRows)
private def box12077_15_gram115_right : Option (Grid 12) := box12077_15_gram115_rightRows.map Grid.ofRows
private theorem box12077_15_gram115_right_eq : splitChild? row12077Orientation.signs box12077_15_gram115_run96 0 0 10 11 (-86070898733552) true = box12077_15_gram115_right := by decide +kernel

private def box12077_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram115_left.bind (run row12077Orientation.signs 11 0x304143baa3b7b376b3a8a38787ba76bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_15_gram116_run0 : Option (Grid 12) := box12077_15_gram116_run0Rows.map Grid.ofRows
private theorem box12077_15_gram116_run0_eq : (box12077_15_gram115_left.bind (run row12077Orientation.signs 11 0x304143baa3b7b376b3a8a38787ba76bab4a9a9b8a6b8)) = box12077_15_gram116_run0 := by decide +kernel

private theorem box12077_15_gram116_run : box12077_15_gram115_left.bind (run row12077Orientation.signs 11 0x304143baa3b7b376b3a8a38787ba76bab4a9a9b8a6b8) = box12077_15_gram116_run0 :=
  box12077_15_gram116_run0_eq

def box12077_15_gram116 : Tree 12 := .close 11 0x304143baa3b7b376b3a8a38787ba76bab4a9a9b8a6b8
private theorem box12077_15_gram116_checked : box12077_15_gram116.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram115_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram116_run (by decide +kernel)

private def box12077_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram115_right.bind (run row12077Orientation.signs 32 0x71a5a19451949174518374637163759253929132613232919231932161a095807230213063204310321097ba74ba54ba76b9b4a963a853a860a8a9b791a761972197a187618797b692b680a67096b286a0b572a58295409591a4a394a194a0949054509293729172603240319580b2307230813061302130431087b976b990b863a860a86498a18797b680a6a286b376a3768276a0b572a532954095b0549054a0837083509293726032403181a097ba87ba76ba75ba84ba54bab4a9a9b8a6b8b5a790b6a0b5a1945092913221304310))).map Grid.toRows)
private def box12077_15_gram117_run0 : Option (Grid 12) := box12077_15_gram117_run0Rows.map Grid.ofRows
private theorem box12077_15_gram117_run0_eq : (box12077_15_gram115_right.bind (run row12077Orientation.signs 32 0x71a5a19451949174518374637163759253929132613232919231932161a095807230213063204310321097ba74ba54ba76b9b4a963a853a860a8a9b791a761972197a187618797b692b680a67096b286a0b572a58295409591a4a394a194a0949054509293729172603240319580b2307230813061302130431087b976b990b863a860a86498a18797b680a6a286b376a3768276a0b572a532954095b0549054a0837083509293726032403181a097ba87ba76ba75ba84ba54bab4a9a9b8a6b8b5a790b6a0b5a1945092913221304310)) = box12077_15_gram117_run0 := by decide +kernel

private def box12077_15_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram117_run0.bind (run row12077Orientation.signs 32 0x71a5a19451949174518374637163759253929132613232919231932161a095807230213063204310321097ba74ba54ba76b9b4a963a853a860a8a9b791a761972197a187618797b692b680a67096b286a0b572a58295409591a4a394a194a0949054509293729172603240319580b2307230813061302130431087b976b990b863a860a86498a18797b680a6a286b376))).map Grid.toRows)
private def box12077_15_gram117_run32 : Option (Grid 12) := box12077_15_gram117_run32Rows.map Grid.ofRows
private theorem box12077_15_gram117_run32_eq : (box12077_15_gram117_run0.bind (run row12077Orientation.signs 32 0x71a5a19451949174518374637163759253929132613232919231932161a095807230213063204310321097ba74ba54ba76b9b4a963a853a860a8a9b791a761972197a187618797b692b680a67096b286a0b572a58295409591a4a394a194a0949054509293729172603240319580b2307230813061302130431087b976b990b863a860a86498a18797b680a6a286b376)) = box12077_15_gram117_run32 := by decide +kernel

private def box12077_15_gram117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram117_run32.bind (run row12077Orientation.signs 32 0x71a5a19451949174518374637163759253929132613232919231932161a095807230213063204310321097ba74ba54ba76b9b4a963a853a860a8a9b791a761972197a187618797b692b680a67096b286))).map Grid.toRows)
private def box12077_15_gram117_run64 : Option (Grid 12) := box12077_15_gram117_run64Rows.map Grid.ofRows
private theorem box12077_15_gram117_run64_eq : (box12077_15_gram117_run32.bind (run row12077Orientation.signs 32 0x71a5a19451949174518374637163759253929132613232919231932161a095807230213063204310321097ba74ba54ba76b9b4a963a853a860a8a9b791a761972197a187618797b692b680a67096b286)) = box12077_15_gram117_run64 := by decide +kernel

private def box12077_15_gram117_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram117_run64.bind (run row12077Orientation.signs 8 0x71a5a194519491745183746371637592))).map Grid.toRows)
private def box12077_15_gram117_run96 : Option (Grid 12) := box12077_15_gram117_run96Rows.map Grid.ofRows
private theorem box12077_15_gram117_run96_eq : (box12077_15_gram117_run64.bind (run row12077Orientation.signs 8 0x71a5a194519491745183746371637592)) = box12077_15_gram117_run96 := by decide +kernel

private theorem box12077_15_gram117_run : box12077_15_gram115_right.bind (run row12077Orientation.signs 104 0x71a5a19451949174518374637163759253929132613232919231932161a095807230213063204310321097ba74ba54ba76b9b4a963a853a860a8a9b791a761972197a187618797b692b680a67096b286a0b572a58295409591a4a394a194a0949054509293729172603240319580b2307230813061302130431087b976b990b863a860a86498a18797b680a6a286b376a3768276a0b572a532954095b0549054a0837083509293726032403181a097ba87ba76ba75ba84ba54bab4a9a9b8a6b8b5a790b6a0b5a1945092913221304310) = box12077_15_gram117_run96 :=
  run_from_eq row12077Orientation.signs 32 72 0x71a5a19451949174518374637163759253929132613232919231932161a095807230213063204310321097ba74ba54ba76b9b4a963a853a860a8a9b791a761972197a187618797b692b680a67096b286a0b572a58295409591a4a394a194a0949054509293729172603240319580b2307230813061302130431087b976b990b863a860a86498a18797b680a6a286b376a3768276a0b572a532954095b0549054a0837083509293726032403181a097ba87ba76ba75ba84ba54bab4a9a9b8a6b8b5a790b6a0b5a1945092913221304310 box12077_15_gram117_run0_eq (run_from_eq row12077Orientation.signs 32 40 0x71a5a19451949174518374637163759253929132613232919231932161a095807230213063204310321097ba74ba54ba76b9b4a963a853a860a8a9b791a761972197a187618797b692b680a67096b286a0b572a58295409591a4a394a194a0949054509293729172603240319580b2307230813061302130431087b976b990b863a860a86498a18797b680a6a286b376 box12077_15_gram117_run32_eq (run_from_eq row12077Orientation.signs 32 8 0x71a5a19451949174518374637163759253929132613232919231932161a095807230213063204310321097ba74ba54ba76b9b4a963a853a860a8a9b791a761972197a187618797b692b680a67096b286 box12077_15_gram117_run64_eq (box12077_15_gram117_run96_eq)))

def box12077_15_gram117 : Tree 12 := .close 104 0x71a5a19451949174518374637163759253929132613232919231932161a095807230213063204310321097ba74ba54ba76b9b4a963a853a860a8a9b791a761972197a187618797b692b680a67096b286a0b572a58295409591a4a394a194a0949054509293729172603240319580b2307230813061302130431087b976b990b863a860a86498a18797b680a6a286b376a3768276a0b572a532954095b0549054a0837083509293726032403181a097ba87ba76ba75ba84ba54bab4a9a9b8a6b8b5a790b6a0b5a1945092913221304310
private theorem box12077_15_gram117_checked : box12077_15_gram117.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram115_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram117_run (by decide +kernel)

def box12077_15_gram115 : Tree 12 := .split 101 0x3295958080a6905460324031431032954095509240319580431090b680a6905450929172603240312130431097b672a532954095905472635092403195806320431076b960a897b6a286829540959054a08340319580431076b997b690b64095905450624031431076b960a897b690b680a640959054a08350626032403143ba76b965b860a8b5a797b690b680a6b3763295a083603254ba93b876a875a8b3a853a860a8a387b586a37682a5329597ba87bab4a9a9b8a6b893b8a0b865a8b3a853a8b0a8a387a286a083 10 11 (-86070898733552) box12077_15_gram116 box12077_15_gram117
private theorem box12077_15_gram115_checked : box12077_15_gram115.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram113_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram115_run box12077_15_gram115_left_eq box12077_15_gram115_right_eq box12077_15_gram116_checked box12077_15_gram117_checked

def box12077_15_gram113 : Tree 12 := .split 8 0x65b9b5a775a8a37697ba87baa9b8a6b8 8 10 (-49486826834799) box12077_15_gram114 box12077_15_gram115
private theorem box12077_15_gram113_checked : box12077_15_gram113.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram109_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram113_run box12077_15_gram113_left_eq box12077_15_gram113_right_eq box12077_15_gram114_checked box12077_15_gram115_checked

def box12077_15_gram109 : Tree 12 := .split 1 0xa085 10 11 (-97309804089542) box12077_15_gram110 box12077_15_gram113
private theorem box12077_15_gram109_checked : box12077_15_gram109.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram107_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram109_run box12077_15_gram109_left_eq box12077_15_gram109_right_eq box12077_15_gram110_checked box12077_15_gram113_checked

def box12077_15_gram107 : Tree 12 := .split 2 0xa6b9a9b8 8 10 (-69097281715996) box12077_15_gram108 box12077_15_gram109
private theorem box12077_15_gram107_checked : box12077_15_gram107.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram106_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram107_run box12077_15_gram107_left_eq box12077_15_gram107_right_eq box12077_15_gram108_checked box12077_15_gram109_checked

private def box12077_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram106_right.bind (run row12077Orientation.signs 3 0xa6b9a9b8a3b7))).map Grid.toRows)
private def box12077_15_gram118_run0 : Option (Grid 12) := box12077_15_gram118_run0Rows.map Grid.ofRows
private theorem box12077_15_gram118_run0_eq : (box12077_15_gram106_right.bind (run row12077Orientation.signs 3 0xa6b9a9b8a3b7)) = box12077_15_gram118_run0 := by decide +kernel

private theorem box12077_15_gram118_run : box12077_15_gram106_right.bind (run row12077Orientation.signs 3 0xa6b9a9b8a3b7) = box12077_15_gram118_run0 :=
  box12077_15_gram118_run0_eq

private def box12077_15_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram118_run0 0 0 8 10 (-69097281715996) false).map Grid.toRows)
private def box12077_15_gram118_left : Option (Grid 12) := box12077_15_gram118_leftRows.map Grid.ofRows
private theorem box12077_15_gram118_left_eq : splitChild? row12077Orientation.signs box12077_15_gram118_run0 0 0 8 10 (-69097281715996) false = box12077_15_gram118_left := by decide +kernel

private def box12077_15_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram118_run0 0 0 8 10 (-69097281715996) true).map Grid.toRows)
private def box12077_15_gram118_right : Option (Grid 12) := box12077_15_gram118_rightRows.map Grid.ofRows
private theorem box12077_15_gram118_right_eq : splitChild? row12077Orientation.signs box12077_15_gram118_run0 0 0 8 10 (-69097281715996) true = box12077_15_gram118_right := by decide +kernel

private def box12077_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram118_left.bind (run row12077Orientation.signs 2 0xa8b6a685))).map Grid.toRows)
private def box12077_15_gram119_run0 : Option (Grid 12) := box12077_15_gram119_run0Rows.map Grid.ofRows
private theorem box12077_15_gram119_run0_eq : (box12077_15_gram118_left.bind (run row12077Orientation.signs 2 0xa8b6a685)) = box12077_15_gram119_run0 := by decide +kernel

private theorem box12077_15_gram119_run : box12077_15_gram118_left.bind (run row12077Orientation.signs 2 0xa8b6a685) = box12077_15_gram119_run0 :=
  box12077_15_gram119_run0_eq

def box12077_15_gram119 : Tree 12 := .close 2 0xa8b6a685
private theorem box12077_15_gram119_checked : box12077_15_gram119.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram118_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram119_run (by decide +kernel)

private def box12077_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram118_right.bind (run row12077Orientation.signs 17 0xb58665a060a897b6a083509276a8a3769085a6b8a0b890b850b8b0a8a685a085a083))).map Grid.toRows)
private def box12077_15_gram120_run0 : Option (Grid 12) := box12077_15_gram120_run0Rows.map Grid.ofRows
private theorem box12077_15_gram120_run0_eq : (box12077_15_gram118_right.bind (run row12077Orientation.signs 17 0xb58665a060a897b6a083509276a8a3769085a6b8a0b890b850b8b0a8a685a085a083)) = box12077_15_gram120_run0 := by decide +kernel

private theorem box12077_15_gram120_run : box12077_15_gram118_right.bind (run row12077Orientation.signs 17 0xb58665a060a897b6a083509276a8a3769085a6b8a0b890b850b8b0a8a685a085a083) = box12077_15_gram120_run0 :=
  box12077_15_gram120_run0_eq

private def box12077_15_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram120_run0 0 0 10 11 (-52354182665582) false).map Grid.toRows)
private def box12077_15_gram120_left : Option (Grid 12) := box12077_15_gram120_leftRows.map Grid.ofRows
private theorem box12077_15_gram120_left_eq : splitChild? row12077Orientation.signs box12077_15_gram120_run0 0 0 10 11 (-52354182665582) false = box12077_15_gram120_left := by decide +kernel

private def box12077_15_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram120_run0 0 0 10 11 (-52354182665582) true).map Grid.toRows)
private def box12077_15_gram120_right : Option (Grid 12) := box12077_15_gram120_rightRows.map Grid.ofRows
private theorem box12077_15_gram120_right_eq : splitChild? row12077Orientation.signs box12077_15_gram120_run0 0 0 10 11 (-52354182665582) true = box12077_15_gram120_right := by decide +kernel

private def box12077_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram120_left.bind (run row12077Orientation.signs 32 0x82b682a5b295b5809580b230b0a8a286b37682959054a0835092a65240319580431054ba76b9b4a9a9b7a3b797b6a286b3764095905450924031b580431097ba54ba76b9b4a9b0a8a9b797b690b640959054a0835092b58097ba54ba76b9b4a9b0a860a8a9b7a3b797b690b6b3764095a0835092a65260324031b580326097ba54ba76b9b4a9b0a860a8a9b7a3b797b690b6a286b376a083a652b58097ba43ba76b9b0a8a9b7a3b797b6a286b37682a576b997b676b997b6a28676b997bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_15_gram121_run0 : Option (Grid 12) := box12077_15_gram121_run0Rows.map Grid.ofRows
private theorem box12077_15_gram121_run0_eq : (box12077_15_gram120_left.bind (run row12077Orientation.signs 32 0x82b682a5b295b5809580b230b0a8a286b37682959054a0835092a65240319580431054ba76b9b4a9a9b7a3b797b6a286b3764095905450924031b580431097ba54ba76b9b4a9b0a8a9b797b690b640959054a0835092b58097ba54ba76b9b4a9b0a860a8a9b7a3b797b690b6b3764095a0835092a65260324031b580326097ba54ba76b9b4a9b0a860a8a9b7a3b797b690b6a286b376a083a652b58097ba43ba76b9b0a8a9b7a3b797b6a286b37682a576b997b676b997b6a28676b997bab4a9a9b8a6b8)) = box12077_15_gram121_run0 := by decide +kernel

private def box12077_15_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram121_run0.bind (run row12077Orientation.signs 32 0x82b682a5b295b5809580b230b0a8a286b37682959054a0835092a65240319580431054ba76b9b4a9a9b7a3b797b6a286b3764095905450924031b580431097ba54ba76b9b4a9b0a8a9b797b690b640959054a0835092b58097ba54ba76b9b4a9b0a860a8a9b7a3b797b690b6b3764095a0835092a65260324031b580326097ba54ba76b9))).map Grid.toRows)
private def box12077_15_gram121_run32 : Option (Grid 12) := box12077_15_gram121_run32Rows.map Grid.ofRows
private theorem box12077_15_gram121_run32_eq : (box12077_15_gram121_run0.bind (run row12077Orientation.signs 32 0x82b682a5b295b5809580b230b0a8a286b37682959054a0835092a65240319580431054ba76b9b4a9a9b7a3b797b6a286b3764095905450924031b580431097ba54ba76b9b4a9b0a8a9b797b690b640959054a0835092b58097ba54ba76b9b4a9b0a860a8a9b7a3b797b690b6b3764095a0835092a65260324031b580326097ba54ba76b9)) = box12077_15_gram121_run32 := by decide +kernel

private def box12077_15_gram121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram121_run32.bind (run row12077Orientation.signs 32 0x82b682a5b295b5809580b230b0a8a286b37682959054a0835092a65240319580431054ba76b9b4a9a9b7a3b797b6a286b3764095905450924031b580431097ba54ba76b9))).map Grid.toRows)
private def box12077_15_gram121_run64 : Option (Grid 12) := box12077_15_gram121_run64Rows.map Grid.ofRows
private theorem box12077_15_gram121_run64_eq : (box12077_15_gram121_run32.bind (run row12077Orientation.signs 32 0x82b682a5b295b5809580b230b0a8a286b37682959054a0835092a65240319580431054ba76b9b4a9a9b7a3b797b6a286b3764095905450924031b580431097ba54ba76b9)) = box12077_15_gram121_run64 := by decide +kernel

private def box12077_15_gram121_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram121_run64.bind (run row12077Orientation.signs 2 0x82b682a5))).map Grid.toRows)
private def box12077_15_gram121_run96 : Option (Grid 12) := box12077_15_gram121_run96Rows.map Grid.ofRows
private theorem box12077_15_gram121_run96_eq : (box12077_15_gram121_run64.bind (run row12077Orientation.signs 2 0x82b682a5)) = box12077_15_gram121_run96 := by decide +kernel

private theorem box12077_15_gram121_run : box12077_15_gram120_left.bind (run row12077Orientation.signs 98 0x82b682a5b295b5809580b230b0a8a286b37682959054a0835092a65240319580431054ba76b9b4a9a9b7a3b797b6a286b3764095905450924031b580431097ba54ba76b9b4a9b0a8a9b797b690b640959054a0835092b58097ba54ba76b9b4a9b0a860a8a9b7a3b797b690b6b3764095a0835092a65260324031b580326097ba54ba76b9b4a9b0a860a8a9b7a3b797b690b6a286b376a083a652b58097ba43ba76b9b0a8a9b7a3b797b6a286b37682a576b997b676b997b6a28676b997bab4a9a9b8a6b8) = box12077_15_gram121_run96 :=
  run_from_eq row12077Orientation.signs 32 66 0x82b682a5b295b5809580b230b0a8a286b37682959054a0835092a65240319580431054ba76b9b4a9a9b7a3b797b6a286b3764095905450924031b580431097ba54ba76b9b4a9b0a8a9b797b690b640959054a0835092b58097ba54ba76b9b4a9b0a860a8a9b7a3b797b690b6b3764095a0835092a65260324031b580326097ba54ba76b9b4a9b0a860a8a9b7a3b797b690b6a286b376a083a652b58097ba43ba76b9b0a8a9b7a3b797b6a286b37682a576b997b676b997b6a28676b997bab4a9a9b8a6b8 box12077_15_gram121_run0_eq (run_from_eq row12077Orientation.signs 32 34 0x82b682a5b295b5809580b230b0a8a286b37682959054a0835092a65240319580431054ba76b9b4a9a9b7a3b797b6a286b3764095905450924031b580431097ba54ba76b9b4a9b0a8a9b797b690b640959054a0835092b58097ba54ba76b9b4a9b0a860a8a9b7a3b797b690b6b3764095a0835092a65260324031b580326097ba54ba76b9 box12077_15_gram121_run32_eq (run_from_eq row12077Orientation.signs 32 2 0x82b682a5b295b5809580b230b0a8a286b37682959054a0835092a65240319580431054ba76b9b4a9a9b7a3b797b6a286b3764095905450924031b580431097ba54ba76b9 box12077_15_gram121_run64_eq (box12077_15_gram121_run96_eq)))

private def box12077_15_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram121_run96 0 0 8 10 (-49486826834799) false).map Grid.toRows)
private def box12077_15_gram121_left : Option (Grid 12) := box12077_15_gram121_leftRows.map Grid.ofRows
private theorem box12077_15_gram121_left_eq : splitChild? row12077Orientation.signs box12077_15_gram121_run96 0 0 8 10 (-49486826834799) false = box12077_15_gram121_left := by decide +kernel

private def box12077_15_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram121_run96 0 0 8 10 (-49486826834799) true).map Grid.toRows)
private def box12077_15_gram121_right : Option (Grid 12) := box12077_15_gram121_rightRows.map Grid.ofRows
private theorem box12077_15_gram121_right_eq : splitChild? row12077Orientation.signs box12077_15_gram121_run96 0 0 8 10 (-49486826834799) true = box12077_15_gram121_right := by decide +kernel

private def box12077_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram121_left.bind (run row12077Orientation.signs 2 0xba86a685))).map Grid.toRows)
private def box12077_15_gram122_run0 : Option (Grid 12) := box12077_15_gram122_run0Rows.map Grid.ofRows
private theorem box12077_15_gram122_run0_eq : (box12077_15_gram121_left.bind (run row12077Orientation.signs 2 0xba86a685)) = box12077_15_gram122_run0 := by decide +kernel

private theorem box12077_15_gram122_run : box12077_15_gram121_left.bind (run row12077Orientation.signs 2 0xba86a685) = box12077_15_gram122_run0 :=
  box12077_15_gram122_run0_eq

def box12077_15_gram122 : Tree 12 := .close 2 0xba86a685
private theorem box12077_15_gram122_checked : box12077_15_gram122.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram121_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram122_run (by decide +kernel)

private def box12077_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram121_right.bind (run row12077Orientation.signs 32 0x632161a021506320321051ba61b863a8b1a861a860a82198a3b7b376a0b5a1949154518353925092a65291326032b13061302130b320321081ba76b9a2b821b893a863a853a8b1a8b0a893b7a38792b682b690b6a1b481b49054a0838173b580b230b1302130b32097ba87ba84ba54ba87b9b4a9a9b8a6b832a8b0a860a8a9b7a3b797b6b286a2868295a183a083))).map Grid.toRows)
private def box12077_15_gram123_run0 : Option (Grid 12) := box12077_15_gram123_run0Rows.map Grid.ofRows
private theorem box12077_15_gram123_run0_eq : (box12077_15_gram121_right.bind (run row12077Orientation.signs 32 0x632161a021506320321051ba61b863a8b1a861a860a82198a3b7b376a0b5a1949154518353925092a65291326032b13061302130b320321081ba76b9a2b821b893a863a853a8b1a8b0a893b7a38792b682b690b6a1b481b49054a0838173b580b230b1302130b32097ba87ba84ba54ba87b9b4a9a9b8a6b832a8b0a860a8a9b7a3b797b6b286a2868295a183a083)) = box12077_15_gram123_run0 := by decide +kernel

private def box12077_15_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram123_run0.bind (run row12077Orientation.signs 32 0x632161a021506320321051ba61b863a8b1a861a860a82198a3b7b376a0b5a1949154518353925092a65291326032b13061302130b320321081ba76b9a2b821b893a863a853a8b1a8b0a893b7a387))).map Grid.toRows)
private def box12077_15_gram123_run32 : Option (Grid 12) := box12077_15_gram123_run32Rows.map Grid.ofRows
private theorem box12077_15_gram123_run32_eq : (box12077_15_gram123_run0.bind (run row12077Orientation.signs 32 0x632161a021506320321051ba61b863a8b1a861a860a82198a3b7b376a0b5a1949154518353925092a65291326032b13061302130b320321081ba76b9a2b821b893a863a853a8b1a8b0a893b7a387)) = box12077_15_gram123_run32 := by decide +kernel

private def box12077_15_gram123_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram123_run32.bind (run row12077Orientation.signs 7 0x632161a021506320321051ba61b8))).map Grid.toRows)
private def box12077_15_gram123_run64 : Option (Grid 12) := box12077_15_gram123_run64Rows.map Grid.ofRows
private theorem box12077_15_gram123_run64_eq : (box12077_15_gram123_run32.bind (run row12077Orientation.signs 7 0x632161a021506320321051ba61b8)) = box12077_15_gram123_run64 := by decide +kernel

private theorem box12077_15_gram123_run : box12077_15_gram121_right.bind (run row12077Orientation.signs 71 0x632161a021506320321051ba61b863a8b1a861a860a82198a3b7b376a0b5a1949154518353925092a65291326032b13061302130b320321081ba76b9a2b821b893a863a853a8b1a8b0a893b7a38792b682b690b6a1b481b49054a0838173b580b230b1302130b32097ba87ba84ba54ba87b9b4a9a9b8a6b832a8b0a860a8a9b7a3b797b6b286a2868295a183a083) = box12077_15_gram123_run64 :=
  run_from_eq row12077Orientation.signs 32 39 0x632161a021506320321051ba61b863a8b1a861a860a82198a3b7b376a0b5a1949154518353925092a65291326032b13061302130b320321081ba76b9a2b821b893a863a853a8b1a8b0a893b7a38792b682b690b6a1b481b49054a0838173b580b230b1302130b32097ba87ba84ba54ba87b9b4a9a9b8a6b832a8b0a860a8a9b7a3b797b6b286a2868295a183a083 box12077_15_gram123_run0_eq (run_from_eq row12077Orientation.signs 32 7 0x632161a021506320321051ba61b863a8b1a861a860a82198a3b7b376a0b5a1949154518353925092a65291326032b13061302130b320321081ba76b9a2b821b893a863a853a8b1a8b0a893b7a387 box12077_15_gram123_run32_eq (box12077_15_gram123_run64_eq))

def box12077_15_gram123 : Tree 12 := .close 71 0x632161a021506320321051ba61b863a8b1a861a860a82198a3b7b376a0b5a1949154518353925092a65291326032b13061302130b320321081ba76b9a2b821b893a863a853a8b1a8b0a893b7a38792b682b690b6a1b481b49054a0838173b580b230b1302130b32097ba87ba84ba54ba87b9b4a9a9b8a6b832a8b0a860a8a9b7a3b797b6b286a2868295a183a083
private theorem box12077_15_gram123_checked : box12077_15_gram123.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram121_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram123_run (by decide +kernel)

def box12077_15_gram121 : Tree 12 := .split 98 0x82b682a5b295b5809580b230b0a8a286b37682959054a0835092a65240319580431054ba76b9b4a9a9b7a3b797b6a286b3764095905450924031b580431097ba54ba76b9b4a9b0a8a9b797b690b640959054a0835092b58097ba54ba76b9b4a9b0a860a8a9b7a3b797b690b6b3764095a0835092a65260324031b580326097ba54ba76b9b4a9b0a860a8a9b7a3b797b690b6a286b376a083a652b58097ba43ba76b9b0a8a9b7a3b797b6a286b37682a576b997b676b997b6a28676b997bab4a9a9b8a6b8 8 10 (-49486826834799) box12077_15_gram122 box12077_15_gram123
private theorem box12077_15_gram121_checked : box12077_15_gram121.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram120_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram121_run box12077_15_gram121_left_eq box12077_15_gram121_right_eq box12077_15_gram122_checked box12077_15_gram123_checked

private def box12077_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram120_right.bind (run row12077Orientation.signs 30 0x10a770b6a0b5b0a560a5a083807350626032b5a065a0b580326076b997b870b8b0a870a860a5a065a083509265a097ba87baa6b8a0b890b8b0a8a3b7))).map Grid.toRows)
private def box12077_15_gram124_run0 : Option (Grid 12) := box12077_15_gram124_run0Rows.map Grid.ofRows
private theorem box12077_15_gram124_run0_eq : (box12077_15_gram120_right.bind (run row12077Orientation.signs 30 0x10a770b6a0b5b0a560a5a083807350626032b5a065a0b580326076b997b870b8b0a870a860a5a065a083509265a097ba87baa6b8a0b890b8b0a8a3b7)) = box12077_15_gram124_run0 := by decide +kernel

private theorem box12077_15_gram124_run : box12077_15_gram120_right.bind (run row12077Orientation.signs 30 0x10a770b6a0b5b0a560a5a083807350626032b5a065a0b580326076b997b870b8b0a870a860a5a065a083509265a097ba87baa6b8a0b890b8b0a8a3b7) = box12077_15_gram124_run0 :=
  box12077_15_gram124_run0_eq

def box12077_15_gram124 : Tree 12 := .close 30 0x10a770b6a0b5b0a560a5a083807350626032b5a065a0b580326076b997b870b8b0a870a860a5a065a083509265a097ba87baa6b8a0b890b8b0a8a3b7
private theorem box12077_15_gram124_checked : box12077_15_gram124.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram120_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram124_run (by decide +kernel)

def box12077_15_gram120 : Tree 12 := .split 17 0xb58665a060a897b6a083509276a8a3769085a6b8a0b890b850b8b0a8a685a085a083 10 11 (-52354182665582) box12077_15_gram121 box12077_15_gram124
private theorem box12077_15_gram120_checked : box12077_15_gram120.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram118_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram120_run box12077_15_gram120_left_eq box12077_15_gram120_right_eq box12077_15_gram121_checked box12077_15_gram124_checked

def box12077_15_gram118 : Tree 12 := .split 3 0xa6b9a9b8a3b7 8 10 (-69097281715996) box12077_15_gram119 box12077_15_gram120
private theorem box12077_15_gram118_checked : box12077_15_gram118.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram106_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram118_run box12077_15_gram118_left_eq box12077_15_gram118_right_eq box12077_15_gram119_checked box12077_15_gram120_checked

def box12077_15_gram106 : Tree 12 := .split 0 0x0 10 11 (-74831993377562) box12077_15_gram107 box12077_15_gram118
private theorem box12077_15_gram106_checked : box12077_15_gram106.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram100_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram106_run box12077_15_gram106_left_eq box12077_15_gram106_right_eq box12077_15_gram107_checked box12077_15_gram118_checked

def box12077_15_gram100 : Tree 12 := .split 0 0x0 8 10 (-108318191478390) box12077_15_gram101 box12077_15_gram106
theorem box12077_15_gram100_checked : box12077_15_gram100.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram100_run box12077_15_gram100_left_eq box12077_15_gram100_right_eq box12077_15_gram101_checked box12077_15_gram106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
