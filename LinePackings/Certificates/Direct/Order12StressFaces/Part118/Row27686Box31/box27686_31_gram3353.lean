module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_31_gram3353_run : box27686_31_gram3352_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3352_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3352_left

private def box27686_31_gram3353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3352_left 0 0 1 7 (-71808159619818) false).map Grid.toRows)
private def box27686_31_gram3353_left : Option (Grid 12) := box27686_31_gram3353_leftRows.map Grid.ofRows
private theorem box27686_31_gram3353_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3352_left 0 0 1 7 (-71808159619818) false = box27686_31_gram3353_left := by decide +kernel

private def box27686_31_gram3353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3352_left 0 0 1 7 (-71808159619818) true).map Grid.toRows)
private def box27686_31_gram3353_right : Option (Grid 12) := box27686_31_gram3353_rightRows.map Grid.ofRows
private theorem box27686_31_gram3353_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3352_left 0 0 1 7 (-71808159619818) true = box27686_31_gram3353_right := by decide +kernel

private def box27686_31_gram3354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3353_left.bind (run row27686Orientation.signs 5 0x81a7713287a132718731))).map Grid.toRows)
private def box27686_31_gram3354_run0 : Option (Grid 12) := box27686_31_gram3354_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3354_run0_eq : (box27686_31_gram3353_left.bind (run row27686Orientation.signs 5 0x81a7713287a132718731)) = box27686_31_gram3354_run0 := by decide +kernel

private theorem box27686_31_gram3354_run : box27686_31_gram3353_left.bind (run row27686Orientation.signs 5 0x81a7713287a132718731) = box27686_31_gram3354_run0 :=
  box27686_31_gram3354_run0_eq

def box27686_31_gram3354 : Tree 12 := .close 5 0x81a7713287a132718731
private theorem box27686_31_gram3354_checked : box27686_31_gram3354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3353_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3354_run (by decide +kernel)

private theorem box27686_31_gram3355_run : box27686_31_gram3353_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3353_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3353_right

private def box27686_31_gram3355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3353_right 0 0 3 7 (139304833608244) false).map Grid.toRows)
private def box27686_31_gram3355_left : Option (Grid 12) := box27686_31_gram3355_leftRows.map Grid.ofRows
private theorem box27686_31_gram3355_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3353_right 0 0 3 7 (139304833608244) false = box27686_31_gram3355_left := by decide +kernel

private def box27686_31_gram3355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3353_right 0 0 3 7 (139304833608244) true).map Grid.toRows)
private def box27686_31_gram3355_right : Option (Grid 12) := box27686_31_gram3355_rightRows.map Grid.ofRows
private theorem box27686_31_gram3355_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3353_right 0 0 3 7 (139304833608244) true = box27686_31_gram3355_right := by decide +kernel

private theorem box27686_31_gram3356_run : box27686_31_gram3355_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3355_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3355_left

private def box27686_31_gram3356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3355_left 0 0 1 10 (52835198318171) false).map Grid.toRows)
private def box27686_31_gram3356_left : Option (Grid 12) := box27686_31_gram3356_leftRows.map Grid.ofRows
private theorem box27686_31_gram3356_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3355_left 0 0 1 10 (52835198318171) false = box27686_31_gram3356_left := by decide +kernel

private def box27686_31_gram3356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3355_left 0 0 1 10 (52835198318171) true).map Grid.toRows)
private def box27686_31_gram3356_right : Option (Grid 12) := box27686_31_gram3356_rightRows.map Grid.ofRows
private theorem box27686_31_gram3356_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3355_left 0 0 1 10 (52835198318171) true = box27686_31_gram3356_right := by decide +kernel

private def box27686_31_gram3357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3356_left.bind (run row27686Orientation.signs 14 0x9174718387a1973181a7a1877183914387a1437187317183817387a1))).map Grid.toRows)
private def box27686_31_gram3357_run0 : Option (Grid 12) := box27686_31_gram3357_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3357_run0_eq : (box27686_31_gram3356_left.bind (run row27686Orientation.signs 14 0x9174718387a1973181a7a1877183914387a1437187317183817387a1)) = box27686_31_gram3357_run0 := by decide +kernel

private theorem box27686_31_gram3357_run : box27686_31_gram3356_left.bind (run row27686Orientation.signs 14 0x9174718387a1973181a7a1877183914387a1437187317183817387a1) = box27686_31_gram3357_run0 :=
  box27686_31_gram3357_run0_eq

def box27686_31_gram3357 : Tree 12 := .close 14 0x9174718387a1973181a7a1877183914387a1437187317183817387a1
private theorem box27686_31_gram3357_checked : box27686_31_gram3357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3356_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3357_run (by decide +kernel)

private def box27686_31_gram3358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3356_right.bind (run row27686Orientation.signs 20 0x983187319031b0a8b78391838173914387a1a08198714371a07197318031718370838173807387a1))).map Grid.toRows)
private def box27686_31_gram3358_run0 : Option (Grid 12) := box27686_31_gram3358_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3358_run0_eq : (box27686_31_gram3356_right.bind (run row27686Orientation.signs 20 0x983187319031b0a8b78391838173914387a1a08198714371a07197318031718370838173807387a1)) = box27686_31_gram3358_run0 := by decide +kernel

private theorem box27686_31_gram3358_run : box27686_31_gram3356_right.bind (run row27686Orientation.signs 20 0x983187319031b0a8b78391838173914387a1a08198714371a07197318031718370838173807387a1) = box27686_31_gram3358_run0 :=
  box27686_31_gram3358_run0_eq

private def box27686_31_gram3358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3358_run0 0 0 3 7 (127636287344539) false).map Grid.toRows)
private def box27686_31_gram3358_left : Option (Grid 12) := box27686_31_gram3358_leftRows.map Grid.ofRows
private theorem box27686_31_gram3358_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3358_run0 0 0 3 7 (127636287344539) false = box27686_31_gram3358_left := by decide +kernel

private def box27686_31_gram3358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3358_run0 0 0 3 7 (127636287344539) true).map Grid.toRows)
private def box27686_31_gram3358_right : Option (Grid 12) := box27686_31_gram3358_rightRows.map Grid.ofRows
private theorem box27686_31_gram3358_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3358_run0 0 0 3 7 (127636287344539) true = box27686_31_gram3358_right := by decide +kernel

private def box27686_31_gram3359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3358_left.bind (run row27686Orientation.signs 32 0xb7812130b198b1979783817380737653637287a1b78198318731903170313270b1979183718370838173765387a175a1b781a980b180b098b197b084978391837183817380736372b78170318490))).map Grid.toRows)
private def box27686_31_gram3359_run0 : Option (Grid 12) := box27686_31_gram3359_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3359_run0_eq : (box27686_31_gram3358_left.bind (run row27686Orientation.signs 32 0xb7812130b198b1979783817380737653637287a1b78198318731903170313270b1979183718370838173765387a175a1b781a980b180b098b197b084978391837183817380736372b78170318490)) = box27686_31_gram3359_run0 := by decide +kernel

private def box27686_31_gram3359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3359_run0.bind (run row27686Orientation.signs 7 0xb7812130b198b197978381738073))).map Grid.toRows)
private def box27686_31_gram3359_run32 : Option (Grid 12) := box27686_31_gram3359_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3359_run32_eq : (box27686_31_gram3359_run0.bind (run row27686Orientation.signs 7 0xb7812130b198b197978381738073)) = box27686_31_gram3359_run32 := by decide +kernel

private theorem box27686_31_gram3359_run : box27686_31_gram3358_left.bind (run row27686Orientation.signs 39 0xb7812130b198b1979783817380737653637287a1b78198318731903170313270b1979183718370838173765387a175a1b781a980b180b098b197b084978391837183817380736372b78170318490) = box27686_31_gram3359_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb7812130b198b1979783817380737653637287a1b78198318731903170313270b1979183718370838173765387a175a1b781a980b180b098b197b084978391837183817380736372b78170318490 box27686_31_gram3359_run0_eq (box27686_31_gram3359_run32_eq)

private def box27686_31_gram3359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3359_run32 0 0 1 10 (64039745413261) false).map Grid.toRows)
private def box27686_31_gram3359_left : Option (Grid 12) := box27686_31_gram3359_leftRows.map Grid.ofRows
private theorem box27686_31_gram3359_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3359_run32 0 0 1 10 (64039745413261) false = box27686_31_gram3359_left := by decide +kernel

private def box27686_31_gram3359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3359_run32 0 0 1 10 (64039745413261) true).map Grid.toRows)
private def box27686_31_gram3359_right : Option (Grid 12) := box27686_31_gram3359_rightRows.map Grid.ofRows
private theorem box27686_31_gram3359_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3359_run32 0 0 1 10 (64039745413261) true = box27686_31_gram3359_right := by decide +kernel

private def box27686_31_gram3360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3359_left.bind (run row27686Orientation.signs 12 0x90b8b072b781b2819831b1979183718370838273817387a1))).map Grid.toRows)
private def box27686_31_gram3360_run0 : Option (Grid 12) := box27686_31_gram3360_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3360_run0_eq : (box27686_31_gram3359_left.bind (run row27686Orientation.signs 12 0x90b8b072b781b2819831b1979183718370838273817387a1)) = box27686_31_gram3360_run0 := by decide +kernel

private theorem box27686_31_gram3360_run : box27686_31_gram3359_left.bind (run row27686Orientation.signs 12 0x90b8b072b781b2819831b1979183718370838273817387a1) = box27686_31_gram3360_run0 :=
  box27686_31_gram3360_run0_eq

def box27686_31_gram3360 : Tree 12 := .close 12 0x90b8b072b781b2819831b1979183718370838273817387a1
private theorem box27686_31_gram3360_checked : box27686_31_gram3360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3359_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3360_run (by decide +kernel)

private def box27686_31_gram3361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3359_right.bind (run row27686Orientation.signs 32 0x98b0b072b781b180b098b197b062b781b2812130b1a9b1976097b79276929672607282a1b78192a0ba80a98096b7b197b79276929672b072b781b281a081a271983197319031703192a0a98032702130b09896b7b1979783918371837083827381738073b7927692967287a1ba81b781b281a081a971a2719831973187319031703192a0a9803270213096b7b19797839183718370838273817380737653b792637287a175a182a1b781b281a081ba71a971a2719831973187319031703192a0a9803270b198b19797839183718370838273817380737653637287a175a182a1a081a971a271))).map Grid.toRows)
private def box27686_31_gram3361_run0 : Option (Grid 12) := box27686_31_gram3361_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3361_run0_eq : (box27686_31_gram3359_right.bind (run row27686Orientation.signs 32 0x98b0b072b781b180b098b197b062b781b2812130b1a9b1976097b79276929672607282a1b78192a0ba80a98096b7b197b79276929672b072b781b281a081a271983197319031703192a0a98032702130b09896b7b1979783918371837083827381738073b7927692967287a1ba81b781b281a081a971a2719831973187319031703192a0a9803270213096b7b19797839183718370838273817380737653b792637287a175a182a1b781b281a081ba71a971a2719831973187319031703192a0a9803270b198b19797839183718370838273817380737653637287a175a182a1a081a971a271)) = box27686_31_gram3361_run0 := by decide +kernel

private def box27686_31_gram3361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3361_run0.bind (run row27686Orientation.signs 32 0x98b0b072b781b180b098b197b062b781b2812130b1a9b1976097b79276929672607282a1b78192a0ba80a98096b7b197b79276929672b072b781b281a081a271983197319031703192a0a98032702130b09896b7b1979783918371837083827381738073b7927692967287a1ba81b781b281a081a971a2719831973187319031703192a0a9803270213096b7b19797839183718370838273817380737653b792637287a175a1))).map Grid.toRows)
private def box27686_31_gram3361_run32 : Option (Grid 12) := box27686_31_gram3361_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3361_run32_eq : (box27686_31_gram3361_run0.bind (run row27686Orientation.signs 32 0x98b0b072b781b180b098b197b062b781b2812130b1a9b1976097b79276929672607282a1b78192a0ba80a98096b7b197b79276929672b072b781b281a081a271983197319031703192a0a98032702130b09896b7b1979783918371837083827381738073b7927692967287a1ba81b781b281a081a971a2719831973187319031703192a0a9803270213096b7b19797839183718370838273817380737653b792637287a175a1)) = box27686_31_gram3361_run32 := by decide +kernel

private def box27686_31_gram3361_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3361_run32.bind (run row27686Orientation.signs 32 0x98b0b072b781b180b098b197b062b781b2812130b1a9b1976097b79276929672607282a1b78192a0ba80a98096b7b197b79276929672b072b781b281a081a271983197319031703192a0a98032702130b09896b7b1979783918371837083827381738073b792))).map Grid.toRows)
private def box27686_31_gram3361_run64 : Option (Grid 12) := box27686_31_gram3361_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3361_run64_eq : (box27686_31_gram3361_run32.bind (run row27686Orientation.signs 32 0x98b0b072b781b180b098b197b062b781b2812130b1a9b1976097b79276929672607282a1b78192a0ba80a98096b7b197b79276929672b072b781b281a081a271983197319031703192a0a98032702130b09896b7b1979783918371837083827381738073b792)) = box27686_31_gram3361_run64 := by decide +kernel

private def box27686_31_gram3361_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3361_run64.bind (run row27686Orientation.signs 19 0x98b0b072b781b180b098b197b062b781b2812130b1a9b1976097b79276929672607282a1b781))).map Grid.toRows)
private def box27686_31_gram3361_run96 : Option (Grid 12) := box27686_31_gram3361_run96Rows.map Grid.ofRows
private theorem box27686_31_gram3361_run96_eq : (box27686_31_gram3361_run64.bind (run row27686Orientation.signs 19 0x98b0b072b781b180b098b197b062b781b2812130b1a9b1976097b79276929672607282a1b781)) = box27686_31_gram3361_run96 := by decide +kernel

private theorem box27686_31_gram3361_run : box27686_31_gram3359_right.bind (run row27686Orientation.signs 115 0x98b0b072b781b180b098b197b062b781b2812130b1a9b1976097b79276929672607282a1b78192a0ba80a98096b7b197b79276929672b072b781b281a081a271983197319031703192a0a98032702130b09896b7b1979783918371837083827381738073b7927692967287a1ba81b781b281a081a971a2719831973187319031703192a0a9803270213096b7b19797839183718370838273817380737653b792637287a175a182a1b781b281a081ba71a971a2719831973187319031703192a0a9803270b198b19797839183718370838273817380737653637287a175a182a1a081a971a271) = box27686_31_gram3361_run96 :=
  run_from_eq row27686Orientation.signs 32 83 0x98b0b072b781b180b098b197b062b781b2812130b1a9b1976097b79276929672607282a1b78192a0ba80a98096b7b197b79276929672b072b781b281a081a271983197319031703192a0a98032702130b09896b7b1979783918371837083827381738073b7927692967287a1ba81b781b281a081a971a2719831973187319031703192a0a9803270213096b7b19797839183718370838273817380737653b792637287a175a182a1b781b281a081ba71a971a2719831973187319031703192a0a9803270b198b19797839183718370838273817380737653637287a175a182a1a081a971a271 box27686_31_gram3361_run0_eq (run_from_eq row27686Orientation.signs 32 51 0x98b0b072b781b180b098b197b062b781b2812130b1a9b1976097b79276929672607282a1b78192a0ba80a98096b7b197b79276929672b072b781b281a081a271983197319031703192a0a98032702130b09896b7b1979783918371837083827381738073b7927692967287a1ba81b781b281a081a971a2719831973187319031703192a0a9803270213096b7b19797839183718370838273817380737653b792637287a175a1 box27686_31_gram3361_run32_eq (run_from_eq row27686Orientation.signs 32 19 0x98b0b072b781b180b098b197b062b781b2812130b1a9b1976097b79276929672607282a1b78192a0ba80a98096b7b197b79276929672b072b781b281a081a271983197319031703192a0a98032702130b09896b7b1979783918371837083827381738073b792 box27686_31_gram3361_run64_eq (box27686_31_gram3361_run96_eq)))

def box27686_31_gram3361 : Tree 12 := .close 115 0x98b0b072b781b180b098b197b062b781b2812130b1a9b1976097b79276929672607282a1b78192a0ba80a98096b7b197b79276929672b072b781b281a081a271983197319031703192a0a98032702130b09896b7b1979783918371837083827381738073b7927692967287a1ba81b781b281a081a971a2719831973187319031703192a0a9803270213096b7b19797839183718370838273817380737653b792637287a175a182a1b781b281a081ba71a971a2719831973187319031703192a0a9803270b198b19797839183718370838273817380737653637287a175a182a1a081a971a271
private theorem box27686_31_gram3361_checked : box27686_31_gram3361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3359_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3361_run (by decide +kernel)

def box27686_31_gram3359 : Tree 12 := .split 39 0xb7812130b198b1979783817380737653637287a1b78198318731903170313270b1979183718370838173765387a175a1b781a980b180b098b197b084978391837183817380736372b78170318490 1 10 (64039745413261) box27686_31_gram3360 box27686_31_gram3361
private theorem box27686_31_gram3359_checked : box27686_31_gram3359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3358_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3359_run box27686_31_gram3359_left_eq box27686_31_gram3359_right_eq box27686_31_gram3360_checked box27686_31_gram3361_checked

private def box27686_31_gram3362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3358_right.bind (run row27686Orientation.signs 3 0x917471839731))).map Grid.toRows)
private def box27686_31_gram3362_run0 : Option (Grid 12) := box27686_31_gram3362_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3362_run0_eq : (box27686_31_gram3358_right.bind (run row27686Orientation.signs 3 0x917471839731)) = box27686_31_gram3362_run0 := by decide +kernel

private theorem box27686_31_gram3362_run : box27686_31_gram3358_right.bind (run row27686Orientation.signs 3 0x917471839731) = box27686_31_gram3362_run0 :=
  box27686_31_gram3362_run0_eq

def box27686_31_gram3362 : Tree 12 := .close 3 0x917471839731
private theorem box27686_31_gram3362_checked : box27686_31_gram3362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3358_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3362_run (by decide +kernel)

def box27686_31_gram3358 : Tree 12 := .split 20 0x983187319031b0a8b78391838173914387a1a08198714371a07197318031718370838173807387a1 3 7 (127636287344539) box27686_31_gram3359 box27686_31_gram3362
private theorem box27686_31_gram3358_checked : box27686_31_gram3358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3356_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3358_run box27686_31_gram3358_left_eq box27686_31_gram3358_right_eq box27686_31_gram3359_checked box27686_31_gram3362_checked

def box27686_31_gram3356 : Tree 12 := .split 0 0x0 1 10 (52835198318171) box27686_31_gram3357 box27686_31_gram3358
private theorem box27686_31_gram3356_checked : box27686_31_gram3356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3355_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3356_run box27686_31_gram3356_left_eq box27686_31_gram3356_right_eq box27686_31_gram3357_checked box27686_31_gram3358_checked

private def box27686_31_gram3363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3355_right.bind (run row27686Orientation.signs 3 0x81a787a18731))).map Grid.toRows)
private def box27686_31_gram3363_run0 : Option (Grid 12) := box27686_31_gram3363_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3363_run0_eq : (box27686_31_gram3355_right.bind (run row27686Orientation.signs 3 0x81a787a18731)) = box27686_31_gram3363_run0 := by decide +kernel

private theorem box27686_31_gram3363_run : box27686_31_gram3355_right.bind (run row27686Orientation.signs 3 0x81a787a18731) = box27686_31_gram3363_run0 :=
  box27686_31_gram3363_run0_eq

def box27686_31_gram3363 : Tree 12 := .close 3 0x81a787a18731
private theorem box27686_31_gram3363_checked : box27686_31_gram3363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3355_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3363_run (by decide +kernel)

def box27686_31_gram3355 : Tree 12 := .split 0 0x0 3 7 (139304833608244) box27686_31_gram3356 box27686_31_gram3363
private theorem box27686_31_gram3355_checked : box27686_31_gram3355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3353_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3355_run box27686_31_gram3355_left_eq box27686_31_gram3355_right_eq box27686_31_gram3356_checked box27686_31_gram3363_checked

def box27686_31_gram3353 : Tree 12 := .split 0 0x0 1 7 (-71808159619818) box27686_31_gram3354 box27686_31_gram3355
theorem box27686_31_gram3353_checked : box27686_31_gram3353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3352_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3353_run box27686_31_gram3353_left_eq box27686_31_gram3353_right_eq box27686_31_gram3354_checked box27686_31_gram3355_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
