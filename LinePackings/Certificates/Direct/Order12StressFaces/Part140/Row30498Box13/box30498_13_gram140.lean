module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.Bounds

/-! # Gram checks for row 30498 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_13_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram139_left.bind (run row30498Orientation.signs 4 0xb76265a7b2a575a2))).map Grid.toRows)
private def box30498_13_gram140_run0 : Option (Grid 12) := box30498_13_gram140_run0Rows.map Grid.ofRows
private theorem box30498_13_gram140_run0_eq : (box30498_13_gram139_left.bind (run row30498Orientation.signs 4 0xb76265a7b2a575a2)) = box30498_13_gram140_run0 := by decide +kernel

private theorem box30498_13_gram140_run : box30498_13_gram139_left.bind (run row30498Orientation.signs 4 0xb76265a7b2a575a2) = box30498_13_gram140_run0 :=
  box30498_13_gram140_run0_eq

private def box30498_13_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram140_run0 0 0 2 10 (-76916731102028) false).map Grid.toRows)
private def box30498_13_gram140_left : Option (Grid 12) := box30498_13_gram140_leftRows.map Grid.ofRows
private theorem box30498_13_gram140_left_eq : splitChild? row30498Orientation.signs box30498_13_gram140_run0 0 0 2 10 (-76916731102028) false = box30498_13_gram140_left := by decide +kernel

private def box30498_13_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram140_run0 0 0 2 10 (-76916731102028) true).map Grid.toRows)
private def box30498_13_gram140_right : Option (Grid 12) := box30498_13_gram140_rightRows.map Grid.ofRows
private theorem box30498_13_gram140_right_eq : splitChild? row30498Orientation.signs box30498_13_gram140_run0 0 0 2 10 (-76916731102028) true = box30498_13_gram140_right := by decide +kernel

private def box30498_13_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram140_left.bind (run row30498Orientation.signs 9 0x547171b07120b052215070a250a2a082a072))).map Grid.toRows)
private def box30498_13_gram141_run0 : Option (Grid 12) := box30498_13_gram141_run0Rows.map Grid.ofRows
private theorem box30498_13_gram141_run0_eq : (box30498_13_gram140_left.bind (run row30498Orientation.signs 9 0x547171b07120b052215070a250a2a082a072)) = box30498_13_gram141_run0 := by decide +kernel

private theorem box30498_13_gram141_run : box30498_13_gram140_left.bind (run row30498Orientation.signs 9 0x547171b07120b052215070a250a2a082a072) = box30498_13_gram141_run0 :=
  box30498_13_gram141_run0_eq

private def box30498_13_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram141_run0 0 0 5 10 (100798781555831) false).map Grid.toRows)
private def box30498_13_gram141_left : Option (Grid 12) := box30498_13_gram141_leftRows.map Grid.ofRows
private theorem box30498_13_gram141_left_eq : splitChild? row30498Orientation.signs box30498_13_gram141_run0 0 0 5 10 (100798781555831) false = box30498_13_gram141_left := by decide +kernel

private def box30498_13_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram141_run0 0 0 5 10 (100798781555831) true).map Grid.toRows)
private def box30498_13_gram141_right : Option (Grid 12) := box30498_13_gram141_rightRows.map Grid.ofRows
private theorem box30498_13_gram141_right_eq : splitChild? row30498Orientation.signs box30498_13_gram141_run0 0 0 5 10 (100798781555831) true = box30498_13_gram141_right := by decide +kernel

private def box30498_13_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram141_left.bind (run row30498Orientation.signs 15 0x53a8a37553a8a37553a8a37553a864758073a38787a582a5b26575a265a2))).map Grid.toRows)
private def box30498_13_gram142_run0 : Option (Grid 12) := box30498_13_gram142_run0Rows.map Grid.ofRows
private theorem box30498_13_gram142_run0_eq : (box30498_13_gram141_left.bind (run row30498Orientation.signs 15 0x53a8a37553a8a37553a8a37553a864758073a38787a582a5b26575a265a2)) = box30498_13_gram142_run0 := by decide +kernel

private theorem box30498_13_gram142_run : box30498_13_gram141_left.bind (run row30498Orientation.signs 15 0x53a8a37553a8a37553a8a37553a864758073a38787a582a5b26575a265a2) = box30498_13_gram142_run0 :=
  box30498_13_gram142_run0_eq

private def box30498_13_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram142_run0 0 0 2 10 (-79651977713123) false).map Grid.toRows)
private def box30498_13_gram142_left : Option (Grid 12) := box30498_13_gram142_leftRows.map Grid.ofRows
private theorem box30498_13_gram142_left_eq : splitChild? row30498Orientation.signs box30498_13_gram142_run0 0 0 2 10 (-79651977713123) false = box30498_13_gram142_left := by decide +kernel

private def box30498_13_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram142_run0 0 0 2 10 (-79651977713123) true).map Grid.toRows)
private def box30498_13_gram142_right : Option (Grid 12) := box30498_13_gram142_rightRows.map Grid.ofRows
private theorem box30498_13_gram142_right_eq : splitChild? row30498Orientation.signs box30498_13_gram142_run0 0 0 2 10 (-79651977713123) true = box30498_13_gram142_right := by decide +kernel

private def box30498_13_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram142_left.bind (run row30498Orientation.signs 32 0x50a44051504140ba54b7b497978350a2a0829842405192ba92b684a574a542a59675b475a954807398539753b0a25471712053a8549721a5a975a37587a2a1b071b0215053a895b742a682a5ba75a375b175b765b26576a275a265a2b0a270a250a2a082ba62))).map Grid.toRows)
private def box30498_13_gram143_run0 : Option (Grid 12) := box30498_13_gram143_run0Rows.map Grid.ofRows
private theorem box30498_13_gram143_run0_eq : (box30498_13_gram142_left.bind (run row30498Orientation.signs 32 0x50a44051504140ba54b7b497978350a2a0829842405192ba92b684a574a542a59675b475a954807398539753b0a25471712053a8549721a5a975a37587a2a1b071b0215053a895b742a682a5ba75a375b175b765b26576a275a265a2b0a270a250a2a082ba62)) = box30498_13_gram143_run0 := by decide +kernel

private def box30498_13_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram143_run0.bind (run row30498Orientation.signs 19 0x50a44051504140ba54b7b497978350a2a0829842405192ba92b684a574a542a59675b475a954))).map Grid.toRows)
private def box30498_13_gram143_run32 : Option (Grid 12) := box30498_13_gram143_run32Rows.map Grid.ofRows
private theorem box30498_13_gram143_run32_eq : (box30498_13_gram143_run0.bind (run row30498Orientation.signs 19 0x50a44051504140ba54b7b497978350a2a0829842405192ba92b684a574a542a59675b475a954)) = box30498_13_gram143_run32 := by decide +kernel

private theorem box30498_13_gram143_run : box30498_13_gram142_left.bind (run row30498Orientation.signs 51 0x50a44051504140ba54b7b497978350a2a0829842405192ba92b684a574a542a59675b475a954807398539753b0a25471712053a8549721a5a975a37587a2a1b071b0215053a895b742a682a5ba75a375b175b765b26576a275a265a2b0a270a250a2a082ba62) = box30498_13_gram143_run32 :=
  run_from_eq row30498Orientation.signs 32 19 0x50a44051504140ba54b7b497978350a2a0829842405192ba92b684a574a542a59675b475a954807398539753b0a25471712053a8549721a5a975a37587a2a1b071b0215053a895b742a682a5ba75a375b175b765b26576a275a265a2b0a270a250a2a082ba62 box30498_13_gram143_run0_eq (box30498_13_gram143_run32_eq)

def box30498_13_gram143 : Tree 12 := .close 51 0x50a44051504140ba54b7b497978350a2a0829842405192ba92b684a574a542a59675b475a954807398539753b0a25471712053a8549721a5a975a37587a2a1b071b0215053a895b742a682a5ba75a375b175b765b26576a275a265a2b0a270a250a2a082ba62
private theorem box30498_13_gram143_checked : box30498_13_gram143.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram142_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram143_run (by decide +kernel)

private def box30498_13_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram142_right.bind (run row30498Orientation.signs 32 0x71b971a5b175a1b491a4a19497839842a1b0712092ba42ba92a7b49742a521a5a975b475b175a1757194978384a2b0a270a2a082a94298425471a1b0712092ba95b792b684a542a521a59675b1759175a9548073985397535471a1b071b02150712053a85497a38721a5a975a37587a2b0a270a250a2a082ba62a1b0215053a895b742a682a5a375b175b765b265807387a276a275a265a2b0a250a2a082ba62))).map Grid.toRows)
private def box30498_13_gram144_run0 : Option (Grid 12) := box30498_13_gram144_run0Rows.map Grid.ofRows
private theorem box30498_13_gram144_run0_eq : (box30498_13_gram142_right.bind (run row30498Orientation.signs 32 0x71b971a5b175a1b491a4a19497839842a1b0712092ba42ba92a7b49742a521a5a975b475b175a1757194978384a2b0a270a2a082a94298425471a1b0712092ba95b792b684a542a521a59675b1759175a9548073985397535471a1b071b02150712053a85497a38721a5a975a37587a2b0a270a250a2a082ba62a1b0215053a895b742a682a5a375b175b765b265807387a276a275a265a2b0a250a2a082ba62)) = box30498_13_gram144_run0 := by decide +kernel

private def box30498_13_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram144_run0.bind (run row30498Orientation.signs 32 0x71b971a5b175a1b491a4a19497839842a1b0712092ba42ba92a7b49742a521a5a975b475b175a1757194978384a2b0a270a2a082a94298425471a1b0712092ba95b792b684a542a521a59675b1759175a9548073985397535471a1b071b02150))).map Grid.toRows)
private def box30498_13_gram144_run32 : Option (Grid 12) := box30498_13_gram144_run32Rows.map Grid.ofRows
private theorem box30498_13_gram144_run32_eq : (box30498_13_gram144_run0.bind (run row30498Orientation.signs 32 0x71b971a5b175a1b491a4a19497839842a1b0712092ba42ba92a7b49742a521a5a975b475b175a1757194978384a2b0a270a2a082a94298425471a1b0712092ba95b792b684a542a521a59675b1759175a9548073985397535471a1b071b02150)) = box30498_13_gram144_run32 := by decide +kernel

private def box30498_13_gram144_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram144_run32.bind (run row30498Orientation.signs 16 0x71b971a5b175a1b491a4a19497839842a1b0712092ba42ba92a7b49742a521a5))).map Grid.toRows)
private def box30498_13_gram144_run64 : Option (Grid 12) := box30498_13_gram144_run64Rows.map Grid.ofRows
private theorem box30498_13_gram144_run64_eq : (box30498_13_gram144_run32.bind (run row30498Orientation.signs 16 0x71b971a5b175a1b491a4a19497839842a1b0712092ba42ba92a7b49742a521a5)) = box30498_13_gram144_run64 := by decide +kernel

private theorem box30498_13_gram144_run : box30498_13_gram142_right.bind (run row30498Orientation.signs 80 0x71b971a5b175a1b491a4a19497839842a1b0712092ba42ba92a7b49742a521a5a975b475b175a1757194978384a2b0a270a2a082a94298425471a1b0712092ba95b792b684a542a521a59675b1759175a9548073985397535471a1b071b02150712053a85497a38721a5a975a37587a2b0a270a250a2a082ba62a1b0215053a895b742a682a5a375b175b765b265807387a276a275a265a2b0a250a2a082ba62) = box30498_13_gram144_run64 :=
  run_from_eq row30498Orientation.signs 32 48 0x71b971a5b175a1b491a4a19497839842a1b0712092ba42ba92a7b49742a521a5a975b475b175a1757194978384a2b0a270a2a082a94298425471a1b0712092ba95b792b684a542a521a59675b1759175a9548073985397535471a1b071b02150712053a85497a38721a5a975a37587a2b0a270a250a2a082ba62a1b0215053a895b742a682a5a375b175b765b265807387a276a275a265a2b0a250a2a082ba62 box30498_13_gram144_run0_eq (run_from_eq row30498Orientation.signs 32 16 0x71b971a5b175a1b491a4a19497839842a1b0712092ba42ba92a7b49742a521a5a975b475b175a1757194978384a2b0a270a2a082a94298425471a1b0712092ba95b792b684a542a521a59675b1759175a9548073985397535471a1b071b02150 box30498_13_gram144_run32_eq (box30498_13_gram144_run64_eq))

def box30498_13_gram144 : Tree 12 := .close 80 0x71b971a5b175a1b491a4a19497839842a1b0712092ba42ba92a7b49742a521a5a975b475b175a1757194978384a2b0a270a2a082a94298425471a1b0712092ba95b792b684a542a521a59675b1759175a9548073985397535471a1b071b02150712053a85497a38721a5a975a37587a2b0a270a250a2a082ba62a1b0215053a895b742a682a5a375b175b765b265807387a276a275a265a2b0a250a2a082ba62
private theorem box30498_13_gram144_checked : box30498_13_gram144.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram142_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram144_run (by decide +kernel)

def box30498_13_gram142 : Tree 12 := .split 15 0x53a8a37553a8a37553a8a37553a864758073a38787a582a5b26575a265a2 2 10 (-79651977713123) box30498_13_gram143 box30498_13_gram144
private theorem box30498_13_gram142_checked : box30498_13_gram142.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram141_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram142_run box30498_13_gram142_left_eq box30498_13_gram142_right_eq box30498_13_gram143_checked box30498_13_gram144_checked

private def box30498_13_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram141_right.bind (run row30498Orientation.signs 10 0x53a8a375807353a8a38787a582a5647575a265a2))).map Grid.toRows)
private def box30498_13_gram145_run0 : Option (Grid 12) := box30498_13_gram145_run0Rows.map Grid.ofRows
private theorem box30498_13_gram145_run0_eq : (box30498_13_gram141_right.bind (run row30498Orientation.signs 10 0x53a8a375807353a8a38787a582a5647575a265a2)) = box30498_13_gram145_run0 := by decide +kernel

private theorem box30498_13_gram145_run : box30498_13_gram141_right.bind (run row30498Orientation.signs 10 0x53a8a375807353a8a38787a582a5647575a265a2) = box30498_13_gram145_run0 :=
  box30498_13_gram145_run0_eq

private def box30498_13_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram145_run0 0 0 2 10 (-79651977713123) false).map Grid.toRows)
private def box30498_13_gram145_left : Option (Grid 12) := box30498_13_gram145_leftRows.map Grid.ofRows
private theorem box30498_13_gram145_left_eq : splitChild? row30498Orientation.signs box30498_13_gram145_run0 0 0 2 10 (-79651977713123) false = box30498_13_gram145_left := by decide +kernel

private def box30498_13_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram145_run0 0 0 2 10 (-79651977713123) true).map Grid.toRows)
private def box30498_13_gram145_right : Option (Grid 12) := box30498_13_gram145_rightRows.map Grid.ofRows
private theorem box30498_13_gram145_right_eq : splitChild? row30498Orientation.signs box30498_13_gram145_run0 0 0 2 10 (-79651977713123) true = box30498_13_gram145_right := by decide +kernel

private def box30498_13_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram145_left.bind (run row30498Orientation.signs 32 0x957696b59574978398425471712092ba95b792a784a574a542a521a5a975a1757194a954978398425471712092ba95b742a521a59175719492749783985384a2a94298425471a1b0712092ba95b784a542a521a5b1759175a95497535471a1b071b053a895b7a375b17587a254a2b0a2ba627150215053a842a682a5a975a375b765b26576a275a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_13_gram146_run0 : Option (Grid 12) := box30498_13_gram146_run0Rows.map Grid.ofRows
private theorem box30498_13_gram146_run0_eq : (box30498_13_gram145_left.bind (run row30498Orientation.signs 32 0x957696b59574978398425471712092ba95b792a784a574a542a521a5a975a1757194a954978398425471712092ba95b742a521a59175719492749783985384a2a94298425471a1b0712092ba95b784a542a521a5b1759175a95497535471a1b071b053a895b7a375b17587a254a2b0a2ba627150215053a842a682a5a975a375b765b26576a275a265a270a250a2a082a072)) = box30498_13_gram146_run0 := by decide +kernel

private def box30498_13_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram146_run0.bind (run row30498Orientation.signs 32 0x957696b59574978398425471712092ba95b792a784a574a542a521a5a975a1757194a954978398425471712092ba95b742a521a59175719492749783985384a2a94298425471a1b0712092ba95b784a542a5))).map Grid.toRows)
private def box30498_13_gram146_run32 : Option (Grid 12) := box30498_13_gram146_run32Rows.map Grid.ofRows
private theorem box30498_13_gram146_run32_eq : (box30498_13_gram146_run0.bind (run row30498Orientation.signs 32 0x957696b59574978398425471712092ba95b792a784a574a542a521a5a975a1757194a954978398425471712092ba95b742a521a59175719492749783985384a2a94298425471a1b0712092ba95b784a542a5)) = box30498_13_gram146_run32 := by decide +kernel

private def box30498_13_gram146_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram146_run32.bind (run row30498Orientation.signs 9 0x957696b59574978398425471712092ba95b7))).map Grid.toRows)
private def box30498_13_gram146_run64 : Option (Grid 12) := box30498_13_gram146_run64Rows.map Grid.ofRows
private theorem box30498_13_gram146_run64_eq : (box30498_13_gram146_run32.bind (run row30498Orientation.signs 9 0x957696b59574978398425471712092ba95b7)) = box30498_13_gram146_run64 := by decide +kernel

private theorem box30498_13_gram146_run : box30498_13_gram145_left.bind (run row30498Orientation.signs 73 0x957696b59574978398425471712092ba95b792a784a574a542a521a5a975a1757194a954978398425471712092ba95b742a521a59175719492749783985384a2a94298425471a1b0712092ba95b784a542a521a5b1759175a95497535471a1b071b053a895b7a375b17587a254a2b0a2ba627150215053a842a682a5a975a375b765b26576a275a265a270a250a2a082a072) = box30498_13_gram146_run64 :=
  run_from_eq row30498Orientation.signs 32 41 0x957696b59574978398425471712092ba95b792a784a574a542a521a5a975a1757194a954978398425471712092ba95b742a521a59175719492749783985384a2a94298425471a1b0712092ba95b784a542a521a5b1759175a95497535471a1b071b053a895b7a375b17587a254a2b0a2ba627150215053a842a682a5a975a375b765b26576a275a265a270a250a2a082a072 box30498_13_gram146_run0_eq (run_from_eq row30498Orientation.signs 32 9 0x957696b59574978398425471712092ba95b792a784a574a542a521a5a975a1757194a954978398425471712092ba95b742a521a59175719492749783985384a2a94298425471a1b0712092ba95b784a542a5 box30498_13_gram146_run32_eq (box30498_13_gram146_run64_eq))

def box30498_13_gram146 : Tree 12 := .close 73 0x957696b59574978398425471712092ba95b792a784a574a542a521a5a975a1757194a954978398425471712092ba95b742a521a59175719492749783985384a2a94298425471a1b0712092ba95b784a542a521a5b1759175a95497535471a1b071b053a895b7a375b17587a254a2b0a2ba627150215053a842a682a5a975a375b765b26576a275a265a270a250a2a082a072
private theorem box30498_13_gram146_checked : box30498_13_gram146.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram145_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram146_run (by decide +kernel)

private def box30498_13_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram145_right.bind (run row30498Orientation.signs 32 0x50a44051504140ba54b7b49774a5b4759783408298425471712092ba92b684a574a542a521a596759574a95498539753a9425471a1b071b0712053a895b792b674a542a521a59675a375b175975370a250a2a0825471a1b0712053a895b7a375b1758073975387a254a2b0a270a2a082ba627150215053a895b742a687a582a5a375b765b26576a275a265a270a250a2a082))).map Grid.toRows)
private def box30498_13_gram147_run0 : Option (Grid 12) := box30498_13_gram147_run0Rows.map Grid.ofRows
private theorem box30498_13_gram147_run0_eq : (box30498_13_gram145_right.bind (run row30498Orientation.signs 32 0x50a44051504140ba54b7b49774a5b4759783408298425471712092ba92b684a574a542a521a596759574a95498539753a9425471a1b071b0712053a895b792b674a542a521a59675a375b175975370a250a2a0825471a1b0712053a895b7a375b1758073975387a254a2b0a270a2a082ba627150215053a895b742a687a582a5a375b765b26576a275a265a270a250a2a082)) = box30498_13_gram147_run0 := by decide +kernel

private def box30498_13_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram147_run0.bind (run row30498Orientation.signs 32 0x50a44051504140ba54b7b49774a5b4759783408298425471712092ba92b684a574a542a521a596759574a95498539753a9425471a1b071b0712053a895b792b674a542a521a59675a375b175975370a250a2))).map Grid.toRows)
private def box30498_13_gram147_run32 : Option (Grid 12) := box30498_13_gram147_run32Rows.map Grid.ofRows
private theorem box30498_13_gram147_run32_eq : (box30498_13_gram147_run0.bind (run row30498Orientation.signs 32 0x50a44051504140ba54b7b49774a5b4759783408298425471712092ba92b684a574a542a521a596759574a95498539753a9425471a1b071b0712053a895b792b674a542a521a59675a375b175975370a250a2)) = box30498_13_gram147_run32 := by decide +kernel

private def box30498_13_gram147_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram147_run32.bind (run row30498Orientation.signs 9 0x50a44051504140ba54b7b49774a5b4759783))).map Grid.toRows)
private def box30498_13_gram147_run64 : Option (Grid 12) := box30498_13_gram147_run64Rows.map Grid.ofRows
private theorem box30498_13_gram147_run64_eq : (box30498_13_gram147_run32.bind (run row30498Orientation.signs 9 0x50a44051504140ba54b7b49774a5b4759783)) = box30498_13_gram147_run64 := by decide +kernel

private theorem box30498_13_gram147_run : box30498_13_gram145_right.bind (run row30498Orientation.signs 73 0x50a44051504140ba54b7b49774a5b4759783408298425471712092ba92b684a574a542a521a596759574a95498539753a9425471a1b071b0712053a895b792b674a542a521a59675a375b175975370a250a2a0825471a1b0712053a895b7a375b1758073975387a254a2b0a270a2a082ba627150215053a895b742a687a582a5a375b765b26576a275a265a270a250a2a082) = box30498_13_gram147_run64 :=
  run_from_eq row30498Orientation.signs 32 41 0x50a44051504140ba54b7b49774a5b4759783408298425471712092ba92b684a574a542a521a596759574a95498539753a9425471a1b071b0712053a895b792b674a542a521a59675a375b175975370a250a2a0825471a1b0712053a895b7a375b1758073975387a254a2b0a270a2a082ba627150215053a895b742a687a582a5a375b765b26576a275a265a270a250a2a082 box30498_13_gram147_run0_eq (run_from_eq row30498Orientation.signs 32 9 0x50a44051504140ba54b7b49774a5b4759783408298425471712092ba92b684a574a542a521a596759574a95498539753a9425471a1b071b0712053a895b792b674a542a521a59675a375b175975370a250a2 box30498_13_gram147_run32_eq (box30498_13_gram147_run64_eq))

def box30498_13_gram147 : Tree 12 := .close 73 0x50a44051504140ba54b7b49774a5b4759783408298425471712092ba92b684a574a542a521a596759574a95498539753a9425471a1b071b0712053a895b792b674a542a521a59675a375b175975370a250a2a0825471a1b0712053a895b7a375b1758073975387a254a2b0a270a2a082ba627150215053a895b742a687a582a5a375b765b26576a275a265a270a250a2a082
private theorem box30498_13_gram147_checked : box30498_13_gram147.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram145_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram147_run (by decide +kernel)

def box30498_13_gram145 : Tree 12 := .split 10 0x53a8a375807353a8a38787a582a5647575a265a2 2 10 (-79651977713123) box30498_13_gram146 box30498_13_gram147
private theorem box30498_13_gram145_checked : box30498_13_gram145.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram141_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram145_run box30498_13_gram145_left_eq box30498_13_gram145_right_eq box30498_13_gram146_checked box30498_13_gram147_checked

def box30498_13_gram141 : Tree 12 := .split 9 0x547171b07120b052215070a250a2a082a072 5 10 (100798781555831) box30498_13_gram142 box30498_13_gram145
private theorem box30498_13_gram141_checked : box30498_13_gram141.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram140_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram141_run box30498_13_gram141_left_eq box30498_13_gram141_right_eq box30498_13_gram142_checked box30498_13_gram145_checked

private theorem box30498_13_gram148_run : box30498_13_gram140_right.bind (run row30498Orientation.signs 0 0x0) = box30498_13_gram140_right :=
  run_from_zero row30498Orientation.signs 0 box30498_13_gram140_right

private def box30498_13_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram140_right 0 0 5 10 (100798781555831) false).map Grid.toRows)
private def box30498_13_gram148_left : Option (Grid 12) := box30498_13_gram148_leftRows.map Grid.ofRows
private theorem box30498_13_gram148_left_eq : splitChild? row30498Orientation.signs box30498_13_gram140_right 0 0 5 10 (100798781555831) false = box30498_13_gram148_left := by decide +kernel

private def box30498_13_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram140_right 0 0 5 10 (100798781555831) true).map Grid.toRows)
private def box30498_13_gram148_right : Option (Grid 12) := box30498_13_gram148_rightRows.map Grid.ofRows
private theorem box30498_13_gram148_right_eq : splitChild? row30498Orientation.signs box30498_13_gram140_right 0 0 5 10 (100798781555831) true = box30498_13_gram148_right := by decide +kernel

private def box30498_13_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram148_left.bind (run row30498Orientation.signs 17 0x53a8a37554717120215053a8807370a250a2a082a38787a582a5ba75b26575a265a2))).map Grid.toRows)
private def box30498_13_gram149_run0 : Option (Grid 12) := box30498_13_gram149_run0Rows.map Grid.ofRows
private theorem box30498_13_gram149_run0_eq : (box30498_13_gram148_left.bind (run row30498Orientation.signs 17 0x53a8a37554717120215053a8807370a250a2a082a38787a582a5ba75b26575a265a2)) = box30498_13_gram149_run0 := by decide +kernel

private theorem box30498_13_gram149_run : box30498_13_gram148_left.bind (run row30498Orientation.signs 17 0x53a8a37554717120215053a8807370a250a2a082a38787a582a5ba75b26575a265a2) = box30498_13_gram149_run0 :=
  box30498_13_gram149_run0_eq

private def box30498_13_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram149_run0 0 0 2 10 (-74181484490934) false).map Grid.toRows)
private def box30498_13_gram149_left : Option (Grid 12) := box30498_13_gram149_leftRows.map Grid.ofRows
private theorem box30498_13_gram149_left_eq : splitChild? row30498Orientation.signs box30498_13_gram149_run0 0 0 2 10 (-74181484490934) false = box30498_13_gram149_left := by decide +kernel

private def box30498_13_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram149_run0 0 0 2 10 (-74181484490934) true).map Grid.toRows)
private def box30498_13_gram149_right : Option (Grid 12) := box30498_13_gram149_rightRows.map Grid.ofRows
private theorem box30498_13_gram149_right_eq : splitChild? row30498Orientation.signs box30498_13_gram149_run0 0 0 2 10 (-74181484490934) true = box30498_13_gram149_right := by decide +kernel

private def box30498_13_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram149_left.bind (run row30498Orientation.signs 32 0x50a4a0824051504140ba54b7b49774a5b4759783984254714051712092ba92b684a542a59675a9548073a9539853975370a250a2a082547171b02150712053a8549721a5a375807387a2b0a270a250a2a082a1b0215053a895b742a682a5ba756475a375b765b265807387a276a275a265a2b0a270a250a2a082))).map Grid.toRows)
private def box30498_13_gram150_run0 : Option (Grid 12) := box30498_13_gram150_run0Rows.map Grid.ofRows
private theorem box30498_13_gram150_run0_eq : (box30498_13_gram149_left.bind (run row30498Orientation.signs 32 0x50a4a0824051504140ba54b7b49774a5b4759783984254714051712092ba92b684a542a59675a9548073a9539853975370a250a2a082547171b02150712053a8549721a5a375807387a2b0a270a250a2a082a1b0215053a895b742a682a5ba756475a375b765b265807387a276a275a265a2b0a270a250a2a082)) = box30498_13_gram150_run0 := by decide +kernel

private def box30498_13_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram150_run0.bind (run row30498Orientation.signs 29 0x50a4a0824051504140ba54b7b49774a5b4759783984254714051712092ba92b684a542a59675a9548073a9539853975370a250a2a082547171b0))).map Grid.toRows)
private def box30498_13_gram150_run32 : Option (Grid 12) := box30498_13_gram150_run32Rows.map Grid.ofRows
private theorem box30498_13_gram150_run32_eq : (box30498_13_gram150_run0.bind (run row30498Orientation.signs 29 0x50a4a0824051504140ba54b7b49774a5b4759783984254714051712092ba92b684a542a59675a9548073a9539853975370a250a2a082547171b0)) = box30498_13_gram150_run32 := by decide +kernel

private theorem box30498_13_gram150_run : box30498_13_gram149_left.bind (run row30498Orientation.signs 61 0x50a4a0824051504140ba54b7b49774a5b4759783984254714051712092ba92b684a542a59675a9548073a9539853975370a250a2a082547171b02150712053a8549721a5a375807387a2b0a270a250a2a082a1b0215053a895b742a682a5ba756475a375b765b265807387a276a275a265a2b0a270a250a2a082) = box30498_13_gram150_run32 :=
  run_from_eq row30498Orientation.signs 32 29 0x50a4a0824051504140ba54b7b49774a5b4759783984254714051712092ba92b684a542a59675a9548073a9539853975370a250a2a082547171b02150712053a8549721a5a375807387a2b0a270a250a2a082a1b0215053a895b742a682a5ba756475a375b765b265807387a276a275a265a2b0a270a250a2a082 box30498_13_gram150_run0_eq (box30498_13_gram150_run32_eq)

def box30498_13_gram150 : Tree 12 := .close 61 0x50a4a0824051504140ba54b7b49774a5b4759783984254714051712092ba92b684a542a59675a9548073a9539853975370a250a2a082547171b02150712053a8549721a5a375807387a2b0a270a250a2a082a1b0215053a895b742a682a5ba756475a375b765b265807387a276a275a265a2b0a270a250a2a082
private theorem box30498_13_gram150_checked : box30498_13_gram150.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram149_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram150_run (by decide +kernel)

private def box30498_13_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram149_right.bind (run row30498Orientation.signs 32 0x543154b943b931b953a895b7b497b397a39797b5b795b4754375b17595749174a954978374839853714384a2984254717120312092ba43b995b7549792b684a542a521a59675b475b3759574a954a953975370a2a0825471a1b071b02150712053a85497a387a375807387a2b0a270a250a2a082215053a895b742a732a774a582a5ba75a375b765b265807387a276a275a265a270a250a2a082))).map Grid.toRows)
private def box30498_13_gram151_run0 : Option (Grid 12) := box30498_13_gram151_run0Rows.map Grid.ofRows
private theorem box30498_13_gram151_run0_eq : (box30498_13_gram149_right.bind (run row30498Orientation.signs 32 0x543154b943b931b953a895b7b497b397a39797b5b795b4754375b17595749174a954978374839853714384a2984254717120312092ba43b995b7549792b684a542a521a59675b475b3759574a954a953975370a2a0825471a1b071b02150712053a85497a387a375807387a2b0a270a250a2a082215053a895b742a732a774a582a5ba75a375b765b265807387a276a275a265a270a250a2a082)) = box30498_13_gram151_run0 := by decide +kernel

private def box30498_13_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram151_run0.bind (run row30498Orientation.signs 32 0x543154b943b931b953a895b7b497b397a39797b5b795b4754375b17595749174a954978374839853714384a2984254717120312092ba43b995b7549792b684a542a521a59675b475b3759574a954a953975370a2a0825471a1b0))).map Grid.toRows)
private def box30498_13_gram151_run32 : Option (Grid 12) := box30498_13_gram151_run32Rows.map Grid.ofRows
private theorem box30498_13_gram151_run32_eq : (box30498_13_gram151_run0.bind (run row30498Orientation.signs 32 0x543154b943b931b953a895b7b497b397a39797b5b795b4754375b17595749174a954978374839853714384a2984254717120312092ba43b995b7549792b684a542a521a59675b475b3759574a954a953975370a2a0825471a1b0)) = box30498_13_gram151_run32 := by decide +kernel

private def box30498_13_gram151_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram151_run32.bind (run row30498Orientation.signs 13 0x543154b943b931b953a895b7b497b397a39797b5b795b4754375))).map Grid.toRows)
private def box30498_13_gram151_run64 : Option (Grid 12) := box30498_13_gram151_run64Rows.map Grid.ofRows
private theorem box30498_13_gram151_run64_eq : (box30498_13_gram151_run32.bind (run row30498Orientation.signs 13 0x543154b943b931b953a895b7b497b397a39797b5b795b4754375)) = box30498_13_gram151_run64 := by decide +kernel

private theorem box30498_13_gram151_run : box30498_13_gram149_right.bind (run row30498Orientation.signs 77 0x543154b943b931b953a895b7b497b397a39797b5b795b4754375b17595749174a954978374839853714384a2984254717120312092ba43b995b7549792b684a542a521a59675b475b3759574a954a953975370a2a0825471a1b071b02150712053a85497a387a375807387a2b0a270a250a2a082215053a895b742a732a774a582a5ba75a375b765b265807387a276a275a265a270a250a2a082) = box30498_13_gram151_run64 :=
  run_from_eq row30498Orientation.signs 32 45 0x543154b943b931b953a895b7b497b397a39797b5b795b4754375b17595749174a954978374839853714384a2984254717120312092ba43b995b7549792b684a542a521a59675b475b3759574a954a953975370a2a0825471a1b071b02150712053a85497a387a375807387a2b0a270a250a2a082215053a895b742a732a774a582a5ba75a375b765b265807387a276a275a265a270a250a2a082 box30498_13_gram151_run0_eq (run_from_eq row30498Orientation.signs 32 13 0x543154b943b931b953a895b7b497b397a39797b5b795b4754375b17595749174a954978374839853714384a2984254717120312092ba43b995b7549792b684a542a521a59675b475b3759574a954a953975370a2a0825471a1b0 box30498_13_gram151_run32_eq (box30498_13_gram151_run64_eq))

def box30498_13_gram151 : Tree 12 := .close 77 0x543154b943b931b953a895b7b497b397a39797b5b795b4754375b17595749174a954978374839853714384a2984254717120312092ba43b995b7549792b684a542a521a59675b475b3759574a954a953975370a2a0825471a1b071b02150712053a85497a387a375807387a2b0a270a250a2a082215053a895b742a732a774a582a5ba75a375b765b265807387a276a275a265a270a250a2a082
private theorem box30498_13_gram151_checked : box30498_13_gram151.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram149_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram151_run (by decide +kernel)

def box30498_13_gram149 : Tree 12 := .split 17 0x53a8a37554717120215053a8807370a250a2a082a38787a582a5ba75b26575a265a2 2 10 (-74181484490934) box30498_13_gram150 box30498_13_gram151
private theorem box30498_13_gram149_checked : box30498_13_gram149.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram148_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram149_run box30498_13_gram149_left_eq box30498_13_gram149_right_eq box30498_13_gram150_checked box30498_13_gram151_checked

private def box30498_13_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram148_right.bind (run row30498Orientation.signs 31 0x53a8a375a1b053a8a375b1755471712053a8a375215053a8a375b0a250a2a08253a8a375807370a2a08253a895b7a38787a582a5ba75b765b26575a265a2))).map Grid.toRows)
private def box30498_13_gram152_run0 : Option (Grid 12) := box30498_13_gram152_run0Rows.map Grid.ofRows
private theorem box30498_13_gram152_run0_eq : (box30498_13_gram148_right.bind (run row30498Orientation.signs 31 0x53a8a375a1b053a8a375b1755471712053a8a375215053a8a375b0a250a2a08253a8a375807370a2a08253a895b7a38787a582a5ba75b765b26575a265a2)) = box30498_13_gram152_run0 := by decide +kernel

private theorem box30498_13_gram152_run : box30498_13_gram148_right.bind (run row30498Orientation.signs 31 0x53a8a375a1b053a8a375b1755471712053a8a375215053a8a375b0a250a2a08253a8a375807370a2a08253a895b7a38787a582a5ba75b765b26575a265a2) = box30498_13_gram152_run0 :=
  box30498_13_gram152_run0_eq

private def box30498_13_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram152_run0 0 0 2 10 (-74181484490934) false).map Grid.toRows)
private def box30498_13_gram152_left : Option (Grid 12) := box30498_13_gram152_leftRows.map Grid.ofRows
private theorem box30498_13_gram152_left_eq : splitChild? row30498Orientation.signs box30498_13_gram152_run0 0 0 2 10 (-74181484490934) false = box30498_13_gram152_left := by decide +kernel

private def box30498_13_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram152_run0 0 0 2 10 (-74181484490934) true).map Grid.toRows)
private def box30498_13_gram152_right : Option (Grid 12) := box30498_13_gram152_rightRows.map Grid.ofRows
private theorem box30498_13_gram152_right_eq : splitChild? row30498Orientation.signs box30498_13_gram152_run0 0 0 2 10 (-74181484490934) true = box30498_13_gram152_right := by decide +kernel

private def box30498_13_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram152_left.bind (run row30498Orientation.signs 32 0x50a4a0824051504140ba54b7b49774a5b47597838073b0a270a250a2a082984254714051712092ba92b684a542a521a596759574a95480739853975370a2a0825471a1b071b0712095b7549721a58073975387a2b0a270a2a082a1b0215053a895b742a687a574a582a5ba75a9756475a375b175b765b2658073975387a276a275a265a2b0a250a2a082))).map Grid.toRows)
private def box30498_13_gram153_run0 : Option (Grid 12) := box30498_13_gram153_run0Rows.map Grid.ofRows
private theorem box30498_13_gram153_run0_eq : (box30498_13_gram152_left.bind (run row30498Orientation.signs 32 0x50a4a0824051504140ba54b7b49774a5b47597838073b0a270a250a2a082984254714051712092ba92b684a542a521a596759574a95480739853975370a2a0825471a1b071b0712095b7549721a58073975387a2b0a270a2a082a1b0215053a895b742a687a574a582a5ba75a9756475a375b175b765b2658073975387a276a275a265a2b0a250a2a082)) = box30498_13_gram153_run0 := by decide +kernel

private def box30498_13_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram153_run0.bind (run row30498Orientation.signs 32 0x50a4a0824051504140ba54b7b49774a5b47597838073b0a270a250a2a082984254714051712092ba92b684a542a521a596759574a95480739853975370a2a0825471a1b071b0712095b7))).map Grid.toRows)
private def box30498_13_gram153_run32 : Option (Grid 12) := box30498_13_gram153_run32Rows.map Grid.ofRows
private theorem box30498_13_gram153_run32_eq : (box30498_13_gram153_run0.bind (run row30498Orientation.signs 32 0x50a4a0824051504140ba54b7b49774a5b47597838073b0a270a250a2a082984254714051712092ba92b684a542a521a596759574a95480739853975370a2a0825471a1b071b0712095b7)) = box30498_13_gram153_run32 := by decide +kernel

private def box30498_13_gram153_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram153_run32.bind (run row30498Orientation.signs 5 0x50a4a0824051504140ba))).map Grid.toRows)
private def box30498_13_gram153_run64 : Option (Grid 12) := box30498_13_gram153_run64Rows.map Grid.ofRows
private theorem box30498_13_gram153_run64_eq : (box30498_13_gram153_run32.bind (run row30498Orientation.signs 5 0x50a4a0824051504140ba)) = box30498_13_gram153_run64 := by decide +kernel

private theorem box30498_13_gram153_run : box30498_13_gram152_left.bind (run row30498Orientation.signs 69 0x50a4a0824051504140ba54b7b49774a5b47597838073b0a270a250a2a082984254714051712092ba92b684a542a521a596759574a95480739853975370a2a0825471a1b071b0712095b7549721a58073975387a2b0a270a2a082a1b0215053a895b742a687a574a582a5ba75a9756475a375b175b765b2658073975387a276a275a265a2b0a250a2a082) = box30498_13_gram153_run64 :=
  run_from_eq row30498Orientation.signs 32 37 0x50a4a0824051504140ba54b7b49774a5b47597838073b0a270a250a2a082984254714051712092ba92b684a542a521a596759574a95480739853975370a2a0825471a1b071b0712095b7549721a58073975387a2b0a270a2a082a1b0215053a895b742a687a574a582a5ba75a9756475a375b175b765b2658073975387a276a275a265a2b0a250a2a082 box30498_13_gram153_run0_eq (run_from_eq row30498Orientation.signs 32 5 0x50a4a0824051504140ba54b7b49774a5b47597838073b0a270a250a2a082984254714051712092ba92b684a542a521a596759574a95480739853975370a2a0825471a1b071b0712095b7 box30498_13_gram153_run32_eq (box30498_13_gram153_run64_eq))

def box30498_13_gram153 : Tree 12 := .close 69 0x50a4a0824051504140ba54b7b49774a5b47597838073b0a270a250a2a082984254714051712092ba92b684a542a521a596759574a95480739853975370a2a0825471a1b071b0712095b7549721a58073975387a2b0a270a2a082a1b0215053a895b742a687a574a582a5ba75a9756475a375b175b765b2658073975387a276a275a265a2b0a250a2a082
private theorem box30498_13_gram153_checked : box30498_13_gram153.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram152_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram153_run (by decide +kernel)

private def box30498_13_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram152_right.bind (run row30498Orientation.signs 32 0x53a8a397539797b59574a9549783748384a298425471712092ba43b995b7549792b684a542a521a59675b475b37571949574a954975370a2a0825471a1b071b0712053a895b7549774a5a375b175917580739853975387a2b0a270a2a08254712150712053a895b742a782a521a5ba75a975a375b765b2658073975387a276a275a265a270a250a2a082))).map Grid.toRows)
private def box30498_13_gram154_run0 : Option (Grid 12) := box30498_13_gram154_run0Rows.map Grid.ofRows
private theorem box30498_13_gram154_run0_eq : (box30498_13_gram152_right.bind (run row30498Orientation.signs 32 0x53a8a397539797b59574a9549783748384a298425471712092ba43b995b7549792b684a542a521a59675b475b37571949574a954975370a2a0825471a1b071b0712053a895b7549774a5a375b175917580739853975387a2b0a270a2a08254712150712053a895b742a782a521a5ba75a975a375b765b2658073975387a276a275a265a270a250a2a082)) = box30498_13_gram154_run0 := by decide +kernel

private def box30498_13_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram154_run0.bind (run row30498Orientation.signs 32 0x53a8a397539797b59574a9549783748384a298425471712092ba43b995b7549792b684a542a521a59675b475b37571949574a954975370a2a0825471a1b071b0712053a895b7549774a5))).map Grid.toRows)
private def box30498_13_gram154_run32 : Option (Grid 12) := box30498_13_gram154_run32Rows.map Grid.ofRows
private theorem box30498_13_gram154_run32_eq : (box30498_13_gram154_run0.bind (run row30498Orientation.signs 32 0x53a8a397539797b59574a9549783748384a298425471712092ba43b995b7549792b684a542a521a59675b475b37571949574a954975370a2a0825471a1b071b0712053a895b7549774a5)) = box30498_13_gram154_run32 := by decide +kernel

private def box30498_13_gram154_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram154_run32.bind (run row30498Orientation.signs 5 0x53a8a397539797b59574))).map Grid.toRows)
private def box30498_13_gram154_run64 : Option (Grid 12) := box30498_13_gram154_run64Rows.map Grid.ofRows
private theorem box30498_13_gram154_run64_eq : (box30498_13_gram154_run32.bind (run row30498Orientation.signs 5 0x53a8a397539797b59574)) = box30498_13_gram154_run64 := by decide +kernel

private theorem box30498_13_gram154_run : box30498_13_gram152_right.bind (run row30498Orientation.signs 69 0x53a8a397539797b59574a9549783748384a298425471712092ba43b995b7549792b684a542a521a59675b475b37571949574a954975370a2a0825471a1b071b0712053a895b7549774a5a375b175917580739853975387a2b0a270a2a08254712150712053a895b742a782a521a5ba75a975a375b765b2658073975387a276a275a265a270a250a2a082) = box30498_13_gram154_run64 :=
  run_from_eq row30498Orientation.signs 32 37 0x53a8a397539797b59574a9549783748384a298425471712092ba43b995b7549792b684a542a521a59675b475b37571949574a954975370a2a0825471a1b071b0712053a895b7549774a5a375b175917580739853975387a2b0a270a2a08254712150712053a895b742a782a521a5ba75a975a375b765b2658073975387a276a275a265a270a250a2a082 box30498_13_gram154_run0_eq (run_from_eq row30498Orientation.signs 32 5 0x53a8a397539797b59574a9549783748384a298425471712092ba43b995b7549792b684a542a521a59675b475b37571949574a954975370a2a0825471a1b071b0712053a895b7549774a5 box30498_13_gram154_run32_eq (box30498_13_gram154_run64_eq))

def box30498_13_gram154 : Tree 12 := .close 69 0x53a8a397539797b59574a9549783748384a298425471712092ba43b995b7549792b684a542a521a59675b475b37571949574a954975370a2a0825471a1b071b0712053a895b7549774a5a375b175917580739853975387a2b0a270a2a08254712150712053a895b742a782a521a5ba75a975a375b765b2658073975387a276a275a265a270a250a2a082
private theorem box30498_13_gram154_checked : box30498_13_gram154.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram152_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram154_run (by decide +kernel)

def box30498_13_gram152 : Tree 12 := .split 31 0x53a8a375a1b053a8a375b1755471712053a8a375215053a8a375b0a250a2a08253a8a375807370a2a08253a895b7a38787a582a5ba75b765b26575a265a2 2 10 (-74181484490934) box30498_13_gram153 box30498_13_gram154
private theorem box30498_13_gram152_checked : box30498_13_gram152.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram148_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram152_run box30498_13_gram152_left_eq box30498_13_gram152_right_eq box30498_13_gram153_checked box30498_13_gram154_checked

def box30498_13_gram148 : Tree 12 := .split 0 0x0 5 10 (100798781555831) box30498_13_gram149 box30498_13_gram152
private theorem box30498_13_gram148_checked : box30498_13_gram148.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram140_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram148_run box30498_13_gram148_left_eq box30498_13_gram148_right_eq box30498_13_gram149_checked box30498_13_gram152_checked

def box30498_13_gram140 : Tree 12 := .split 4 0xb76265a7b2a575a2 2 10 (-76916731102028) box30498_13_gram141 box30498_13_gram148
theorem box30498_13_gram140_checked : box30498_13_gram140.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram139_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram140_run box30498_13_gram140_left_eq box30498_13_gram140_right_eq box30498_13_gram141_checked box30498_13_gram148_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
