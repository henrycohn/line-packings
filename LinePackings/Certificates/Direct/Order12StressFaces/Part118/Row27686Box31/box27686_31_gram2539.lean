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
private theorem box27686_31_gram2539_run : box27686_31_gram2533_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2533_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2533_right

private def box27686_31_gram2539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2533_right 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram2539_left : Option (Grid 12) := box27686_31_gram2539_leftRows.map Grid.ofRows
private theorem box27686_31_gram2539_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2533_right 0 0 1 7 (-84797596348971) false = box27686_31_gram2539_left := by decide +kernel

private def box27686_31_gram2539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2533_right 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram2539_right : Option (Grid 12) := box27686_31_gram2539_rightRows.map Grid.ofRows
private theorem box27686_31_gram2539_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2533_right 0 0 1 7 (-84797596348971) true = box27686_31_gram2539_right := by decide +kernel

private def box27686_31_gram2540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2539_left.bind (run row27686Orientation.signs 12 0xa051a34150314031927075a1a47163715371437132717031))).map Grid.toRows)
private def box27686_31_gram2540_run0 : Option (Grid 12) := box27686_31_gram2540_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2540_run0_eq : (box27686_31_gram2539_left.bind (run row27686Orientation.signs 12 0xa051a34150314031927075a1a47163715371437132717031)) = box27686_31_gram2540_run0 := by decide +kernel

private theorem box27686_31_gram2540_run : box27686_31_gram2539_left.bind (run row27686Orientation.signs 12 0xa051a34150314031927075a1a47163715371437132717031) = box27686_31_gram2540_run0 :=
  box27686_31_gram2540_run0_eq

private def box27686_31_gram2540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2540_run0 0 0 3 7 (63243988010995) false).map Grid.toRows)
private def box27686_31_gram2540_left : Option (Grid 12) := box27686_31_gram2540_leftRows.map Grid.ofRows
private theorem box27686_31_gram2540_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2540_run0 0 0 3 7 (63243988010995) false = box27686_31_gram2540_left := by decide +kernel

private def box27686_31_gram2540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2540_run0 0 0 3 7 (63243988010995) true).map Grid.toRows)
private def box27686_31_gram2540_right : Option (Grid 12) := box27686_31_gram2540_rightRows.map Grid.ofRows
private theorem box27686_31_gram2540_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2540_run0 0 0 3 7 (63243988010995) true = box27686_31_gram2540_right := by decide +kernel

private def box27686_31_gram2541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2540_left.bind (run row27686Orientation.signs 22 0x879381939873a9409840974084a787a3a073907380736372a341403132709740213087a39143537143717031))).map Grid.toRows)
private def box27686_31_gram2541_run0 : Option (Grid 12) := box27686_31_gram2541_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2541_run0_eq : (box27686_31_gram2540_left.bind (run row27686Orientation.signs 22 0x879381939873a9409840974084a787a3a073907380736372a341403132709740213087a39143537143717031)) = box27686_31_gram2541_run0 := by decide +kernel

private theorem box27686_31_gram2541_run : box27686_31_gram2540_left.bind (run row27686Orientation.signs 22 0x879381939873a9409840974084a787a3a073907380736372a341403132709740213087a39143537143717031) = box27686_31_gram2541_run0 :=
  box27686_31_gram2541_run0_eq

private def box27686_31_gram2541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2541_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2541_left : Option (Grid 12) := box27686_31_gram2541_leftRows.map Grid.ofRows
private theorem box27686_31_gram2541_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2541_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2541_left := by decide +kernel

private def box27686_31_gram2541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2541_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2541_right : Option (Grid 12) := box27686_31_gram2541_rightRows.map Grid.ofRows
private theorem box27686_31_gram2541_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2541_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2541_right := by decide +kernel

private def box27686_31_gram2542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2541_left.bind (run row27686Orientation.signs 32 0x8162826186b996b861a598a396a38193827391736352a621862121a03270a94086b961a598a387a396a390a38193a9839783a273827352739173a073a653635253717051a341a940a67597a387a3a983527375a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2542_run0 : Option (Grid 12) := box27686_31_gram2542_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2542_run0_eq : (box27686_31_gram2541_left.bind (run row27686Orientation.signs 32 0x8162826186b996b861a598a396a38193827391736352a621862121a03270a94086b961a598a387a396a390a38193a9839783a273827352739173a073a653635253717051a341a940a67597a387a3a983527375a1a471a051a341)) = box27686_31_gram2542_run0 := by decide +kernel

private def box27686_31_gram2542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2542_run0.bind (run row27686Orientation.signs 13 0x8162826186b996b861a598a396a38193827391736352a6218621))).map Grid.toRows)
private def box27686_31_gram2542_run32 : Option (Grid 12) := box27686_31_gram2542_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2542_run32_eq : (box27686_31_gram2542_run0.bind (run row27686Orientation.signs 13 0x8162826186b996b861a598a396a38193827391736352a6218621)) = box27686_31_gram2542_run32 := by decide +kernel

private theorem box27686_31_gram2542_run : box27686_31_gram2541_left.bind (run row27686Orientation.signs 45 0x8162826186b996b861a598a396a38193827391736352a621862121a03270a94086b961a598a387a396a390a38193a9839783a273827352739173a073a653635253717051a341a940a67597a387a3a983527375a1a471a051a341) = box27686_31_gram2542_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x8162826186b996b861a598a396a38193827391736352a621862121a03270a94086b961a598a387a396a390a38193a9839783a273827352739173a073a653635253717051a341a940a67597a387a3a983527375a1a471a051a341 box27686_31_gram2542_run0_eq (box27686_31_gram2542_run32_eq)

def box27686_31_gram2542 : Tree 12 := .close 45 0x8162826186b996b861a598a396a38193827391736352a621862121a03270a94086b961a598a387a396a390a38193a9839783a273827352739173a073a653635253717051a341a940a67597a387a3a983527375a1a471a051a341
private theorem box27686_31_gram2542_checked : box27686_31_gram2542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2541_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2542_run (by decide +kernel)

private def box27686_31_gram2543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2541_right.bind (run row27686Orientation.signs 32 0x9276769596759765926596a395a392a3a98395735263a653a38295627632967182617621632192a021a0a940974086b963a996b861a598a396a392a390a381939783a2738273527391736352a0515031a621862182a021a03270a94086b961a598a387a396a390a3a98397839873a27382735273a0738073a6537653635253717051a341a940a67587a390a3a9835273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2543_run0 : Option (Grid 12) := box27686_31_gram2543_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2543_run0_eq : (box27686_31_gram2541_right.bind (run row27686Orientation.signs 32 0x9276769596759765926596a395a392a3a98395735263a653a38295627632967182617621632192a021a0a940974086b963a996b861a598a396a392a390a381939783a2738273527391736352a0515031a621862182a021a03270a94086b961a598a387a396a390a3a98397839873a27382735273a0738073a6537653635253717051a341a940a67587a390a3a9835273a07375a1a471a051a341)) = box27686_31_gram2543_run0 := by decide +kernel

private def box27686_31_gram2543_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2543_run0.bind (run row27686Orientation.signs 32 0x9276769596759765926596a395a392a3a98395735263a653a38295627632967182617621632192a021a0a940974086b963a996b861a598a396a392a390a381939783a2738273527391736352a0515031a621862182a021a03270))).map Grid.toRows)
private def box27686_31_gram2543_run32 : Option (Grid 12) := box27686_31_gram2543_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2543_run32_eq : (box27686_31_gram2543_run0.bind (run row27686Orientation.signs 32 0x9276769596759765926596a395a392a3a98395735263a653a38295627632967182617621632192a021a0a940974086b963a996b861a598a396a392a390a381939783a2738273527391736352a0515031a621862182a021a03270)) = box27686_31_gram2543_run32 := by decide +kernel

private def box27686_31_gram2543_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2543_run32.bind (run row27686Orientation.signs 13 0x9276769596759765926596a395a392a3a98395735263a653a382))).map Grid.toRows)
private def box27686_31_gram2543_run64 : Option (Grid 12) := box27686_31_gram2543_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2543_run64_eq : (box27686_31_gram2543_run32.bind (run row27686Orientation.signs 13 0x9276769596759765926596a395a392a3a98395735263a653a382)) = box27686_31_gram2543_run64 := by decide +kernel

private theorem box27686_31_gram2543_run : box27686_31_gram2541_right.bind (run row27686Orientation.signs 77 0x9276769596759765926596a395a392a3a98395735263a653a38295627632967182617621632192a021a0a940974086b963a996b861a598a396a392a390a381939783a2738273527391736352a0515031a621862182a021a03270a94086b961a598a387a396a390a3a98397839873a27382735273a0738073a6537653635253717051a341a940a67587a390a3a9835273a07375a1a471a051a341) = box27686_31_gram2543_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x9276769596759765926596a395a392a3a98395735263a653a38295627632967182617621632192a021a0a940974086b963a996b861a598a396a392a390a381939783a2738273527391736352a0515031a621862182a021a03270a94086b961a598a387a396a390a3a98397839873a27382735273a0738073a6537653635253717051a341a940a67587a390a3a9835273a07375a1a471a051a341 box27686_31_gram2543_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x9276769596759765926596a395a392a3a98395735263a653a38295627632967182617621632192a021a0a940974086b963a996b861a598a396a392a390a381939783a2738273527391736352a0515031a621862182a021a03270 box27686_31_gram2543_run32_eq (box27686_31_gram2543_run64_eq))

def box27686_31_gram2543 : Tree 12 := .close 77 0x9276769596759765926596a395a392a3a98395735263a653a38295627632967182617621632192a021a0a940974086b963a996b861a598a396a392a390a381939783a2738273527391736352a0515031a621862182a021a03270a94086b961a598a387a396a390a3a98397839873a27382735273a0738073a6537653635253717051a341a940a67587a390a3a9835273a07375a1a471a051a341
private theorem box27686_31_gram2543_checked : box27686_31_gram2543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2541_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2543_run (by decide +kernel)

def box27686_31_gram2541 : Tree 12 := .split 22 0x879381939873a9409840974084a787a3a073907380736372a341403132709740213087a39143537143717031 1 10 (136869301531349) box27686_31_gram2542 box27686_31_gram2543
private theorem box27686_31_gram2541_checked : box27686_31_gram2541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2540_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2541_run box27686_31_gram2541_left_eq box27686_31_gram2541_right_eq box27686_31_gram2542_checked box27686_31_gram2543_checked

private def box27686_31_gram2544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2540_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a6218193987361529840974021308493a2735273807376536372a34140313270a940984084a787a380739143537143713271705175317031))).map Grid.toRows)
private def box27686_31_gram2544_run0 : Option (Grid 12) := box27686_31_gram2544_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2544_run0_eq : (box27686_31_gram2540_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a6218193987361529840974021308493a2735273807376536372a34140313270a940984084a787a380739143537143713271705175317031)) = box27686_31_gram2544_run0 := by decide +kernel

private def box27686_31_gram2544_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2544_run0.bind (run row27686Orientation.signs 5 0x61a5a62161a5a62161a5))).map Grid.toRows)
private def box27686_31_gram2544_run32 : Option (Grid 12) := box27686_31_gram2544_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2544_run32_eq : (box27686_31_gram2544_run0.bind (run row27686Orientation.signs 5 0x61a5a62161a5a62161a5)) = box27686_31_gram2544_run32 := by decide +kernel

private theorem box27686_31_gram2544_run : box27686_31_gram2540_right.bind (run row27686Orientation.signs 37 0x61a5a62161a5a62161a5a62161a5a62161a5a6218193987361529840974021308493a2735273807376536372a34140313270a940984084a787a380739143537143713271705175317031) = box27686_31_gram2544_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x61a5a62161a5a62161a5a62161a5a62161a5a6218193987361529840974021308493a2735273807376536372a34140313270a940984084a787a380739143537143713271705175317031 box27686_31_gram2544_run0_eq (box27686_31_gram2544_run32_eq)

private def box27686_31_gram2544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2544_run32 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2544_left : Option (Grid 12) := box27686_31_gram2544_leftRows.map Grid.ofRows
private theorem box27686_31_gram2544_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2544_run32 0 0 1 10 (136869301531349) false = box27686_31_gram2544_left := by decide +kernel

private def box27686_31_gram2544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2544_run32 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2544_right : Option (Grid 12) := box27686_31_gram2544_rightRows.map Grid.ofRows
private theorem box27686_31_gram2544_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2544_run32 0 0 1 10 (136869301531349) true = box27686_31_gram2544_right := by decide +kernel

private def box27686_31_gram2545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2544_left.bind (run row27686Orientation.signs 22 0x86b996b898b698a3a98398739671a341862182a086b961a587a380a3a273a0739671a471a051a341a6217621))).map Grid.toRows)
private def box27686_31_gram2545_run0 : Option (Grid 12) := box27686_31_gram2545_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2545_run0_eq : (box27686_31_gram2544_left.bind (run row27686Orientation.signs 22 0x86b996b898b698a3a98398739671a341862182a086b961a587a380a3a273a0739671a471a051a341a6217621)) = box27686_31_gram2545_run0 := by decide +kernel

private theorem box27686_31_gram2545_run : box27686_31_gram2544_left.bind (run row27686Orientation.signs 22 0x86b996b898b698a3a98398739671a341862182a086b961a587a380a3a273a0739671a471a051a341a6217621) = box27686_31_gram2545_run0 :=
  box27686_31_gram2545_run0_eq

def box27686_31_gram2545 : Tree 12 := .close 22 0x86b996b898b698a3a98398739671a341862182a086b961a587a380a3a273a0739671a471a051a341a6217621
private theorem box27686_31_gram2545_checked : box27686_31_gram2545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2544_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2545_run (by decide +kernel)

private def box27686_31_gram2546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2544_right.bind (run row27686Orientation.signs 32 0x8162826182a086b996b898b661a59873a27380739671a341a6218621762182a032a0974086b961a587a390a380a3a983a273a0739671a471a051a341a6217621))).map Grid.toRows)
private def box27686_31_gram2546_run0 : Option (Grid 12) := box27686_31_gram2546_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2546_run0_eq : (box27686_31_gram2544_right.bind (run row27686Orientation.signs 32 0x8162826182a086b996b898b661a59873a27380739671a341a6218621762182a032a0974086b961a587a390a380a3a983a273a0739671a471a051a341a6217621)) = box27686_31_gram2546_run0 := by decide +kernel

private theorem box27686_31_gram2546_run : box27686_31_gram2544_right.bind (run row27686Orientation.signs 32 0x8162826182a086b996b898b661a59873a27380739671a341a6218621762182a032a0974086b961a587a390a380a3a983a273a0739671a471a051a341a6217621) = box27686_31_gram2546_run0 :=
  box27686_31_gram2546_run0_eq

def box27686_31_gram2546 : Tree 12 := .close 32 0x8162826182a086b996b898b661a59873a27380739671a341a6218621762182a032a0974086b961a587a390a380a3a983a273a0739671a471a051a341a6217621
private theorem box27686_31_gram2546_checked : box27686_31_gram2546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2544_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2546_run (by decide +kernel)

def box27686_31_gram2544 : Tree 12 := .split 37 0x61a5a62161a5a62161a5a62161a5a62161a5a6218193987361529840974021308493a2735273807376536372a34140313270a940984084a787a380739143537143713271705175317031 1 10 (136869301531349) box27686_31_gram2545 box27686_31_gram2546
private theorem box27686_31_gram2544_checked : box27686_31_gram2544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2540_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2544_run box27686_31_gram2544_left_eq box27686_31_gram2544_right_eq box27686_31_gram2545_checked box27686_31_gram2546_checked

def box27686_31_gram2540 : Tree 12 := .split 12 0xa051a34150314031927075a1a47163715371437132717031 3 7 (63243988010995) box27686_31_gram2541 box27686_31_gram2544
private theorem box27686_31_gram2540_checked : box27686_31_gram2540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2539_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2540_run box27686_31_gram2540_left_eq box27686_31_gram2540_right_eq box27686_31_gram2541_checked box27686_31_gram2544_checked

private def box27686_31_gram2547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2539_right.bind (run row27686Orientation.signs 3 0x75a1a4716371))).map Grid.toRows)
private def box27686_31_gram2547_run0 : Option (Grid 12) := box27686_31_gram2547_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2547_run0_eq : (box27686_31_gram2539_right.bind (run row27686Orientation.signs 3 0x75a1a4716371)) = box27686_31_gram2547_run0 := by decide +kernel

private theorem box27686_31_gram2547_run : box27686_31_gram2539_right.bind (run row27686Orientation.signs 3 0x75a1a4716371) = box27686_31_gram2547_run0 :=
  box27686_31_gram2547_run0_eq

private def box27686_31_gram2547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2547_run0 0 0 3 7 (63243988010995) false).map Grid.toRows)
private def box27686_31_gram2547_left : Option (Grid 12) := box27686_31_gram2547_leftRows.map Grid.ofRows
private theorem box27686_31_gram2547_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2547_run0 0 0 3 7 (63243988010995) false = box27686_31_gram2547_left := by decide +kernel

private def box27686_31_gram2547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2547_run0 0 0 3 7 (63243988010995) true).map Grid.toRows)
private def box27686_31_gram2547_right : Option (Grid 12) := box27686_31_gram2547_rightRows.map Grid.ofRows
private theorem box27686_31_gram2547_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2547_run0 0 0 3 7 (63243988010995) true = box27686_31_gram2547_right := by decide +kernel

private def box27686_31_gram2548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2547_left.bind (run row27686Orientation.signs 14 0x9840974021738073637250314031327084a787a3a371537143717031))).map Grid.toRows)
private def box27686_31_gram2548_run0 : Option (Grid 12) := box27686_31_gram2548_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2548_run0_eq : (box27686_31_gram2547_left.bind (run row27686Orientation.signs 14 0x9840974021738073637250314031327084a787a3a371537143717031)) = box27686_31_gram2548_run0 := by decide +kernel

private theorem box27686_31_gram2548_run : box27686_31_gram2547_left.bind (run row27686Orientation.signs 14 0x9840974021738073637250314031327084a787a3a371537143717031) = box27686_31_gram2548_run0 :=
  box27686_31_gram2548_run0_eq

private def box27686_31_gram2548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2548_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2548_left : Option (Grid 12) := box27686_31_gram2548_leftRows.map Grid.ofRows
private theorem box27686_31_gram2548_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2548_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2548_left := by decide +kernel

private def box27686_31_gram2548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2548_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2548_right : Option (Grid 12) := box27686_31_gram2548_rightRows.map Grid.ofRows
private theorem box27686_31_gram2548_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2548_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2548_right := by decide +kernel

private def box27686_31_gram2549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2548_left.bind (run row27686Orientation.signs 32 0x716561827632826186b963a996b896718621762186b996b861a598a396a397839873827391436352a341a6218621a940974043a761a587a38193a9839873a27382735273a65376539143904363525371a341403132a0984084a743a7a67587a3527375a182a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram2549_run0 : Option (Grid 12) := box27686_31_gram2549_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2549_run0_eq : (box27686_31_gram2548_left.bind (run row27686Orientation.signs 32 0x716561827632826186b963a996b896718621762186b996b861a598a396a397839873827391436352a341a6218621a940974043a761a587a38193a9839873a27382735273a65376539143904363525371a341403132a0984084a743a7a67587a3527375a182a1a471a371a051)) = box27686_31_gram2549_run0 := by decide +kernel

private def box27686_31_gram2549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2549_run0.bind (run row27686Orientation.signs 22 0x716561827632826186b963a996b896718621762186b996b861a598a396a397839873827391436352a341a621))).map Grid.toRows)
private def box27686_31_gram2549_run32 : Option (Grid 12) := box27686_31_gram2549_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2549_run32_eq : (box27686_31_gram2549_run0.bind (run row27686Orientation.signs 22 0x716561827632826186b963a996b896718621762186b996b861a598a396a397839873827391436352a341a621)) = box27686_31_gram2549_run32 := by decide +kernel

private theorem box27686_31_gram2549_run : box27686_31_gram2548_left.bind (run row27686Orientation.signs 54 0x716561827632826186b963a996b896718621762186b996b861a598a396a397839873827391436352a341a6218621a940974043a761a587a38193a9839873a27382735273a65376539143904363525371a341403132a0984084a743a7a67587a3527375a182a1a471a371a051) = box27686_31_gram2549_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x716561827632826186b963a996b896718621762186b996b861a598a396a397839873827391436352a341a6218621a940974043a761a587a38193a9839873a27382735273a65376539143904363525371a341403132a0984084a743a7a67587a3527375a182a1a471a371a051 box27686_31_gram2549_run0_eq (box27686_31_gram2549_run32_eq)

def box27686_31_gram2549 : Tree 12 := .close 54 0x716561827632826186b963a996b896718621762186b996b861a598a396a397839873827391436352a341a6218621a940974043a761a587a38193a9839873a27382735273a65376539143904363525371a341403132a0984084a743a7a67587a3527375a182a1a471a371a051
private theorem box27686_31_gram2549_checked : box27686_31_gram2549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2548_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2549_run (by decide +kernel)

private def box27686_31_gram2550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2548_right.bind (run row27686Orientation.signs 32 0x98b69873967186217621974086b996b861a596759043967195714031a6218621762143a761a581939873a2738273a62132a0974061a587a3a65376539143904363525371a341403143a7a273527375a182a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2550_run0 : Option (Grid 12) := box27686_31_gram2550_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2550_run0_eq : (box27686_31_gram2548_right.bind (run row27686Orientation.signs 32 0x98b69873967186217621974086b996b861a596759043967195714031a6218621762143a761a581939873a2738273a62132a0974061a587a3a65376539143904363525371a341403143a7a273527375a182a1a471a051a341)) = box27686_31_gram2550_run0 := by decide +kernel

private def box27686_31_gram2550_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2550_run0.bind (run row27686Orientation.signs 12 0x98b69873967186217621974086b996b861a5967590439671))).map Grid.toRows)
private def box27686_31_gram2550_run32 : Option (Grid 12) := box27686_31_gram2550_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2550_run32_eq : (box27686_31_gram2550_run0.bind (run row27686Orientation.signs 12 0x98b69873967186217621974086b996b861a5967590439671)) = box27686_31_gram2550_run32 := by decide +kernel

private theorem box27686_31_gram2550_run : box27686_31_gram2548_right.bind (run row27686Orientation.signs 44 0x98b69873967186217621974086b996b861a596759043967195714031a6218621762143a761a581939873a2738273a62132a0974061a587a3a65376539143904363525371a341403143a7a273527375a182a1a471a051a341) = box27686_31_gram2550_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b69873967186217621974086b996b861a596759043967195714031a6218621762143a761a581939873a2738273a62132a0974061a587a3a65376539143904363525371a341403143a7a273527375a182a1a471a051a341 box27686_31_gram2550_run0_eq (box27686_31_gram2550_run32_eq)

def box27686_31_gram2550 : Tree 12 := .close 44 0x98b69873967186217621974086b996b861a596759043967195714031a6218621762143a761a581939873a2738273a62132a0974061a587a3a65376539143904363525371a341403143a7a273527375a182a1a471a051a341
private theorem box27686_31_gram2550_checked : box27686_31_gram2550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2548_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2550_run (by decide +kernel)

def box27686_31_gram2548 : Tree 12 := .split 14 0x9840974021738073637250314031327084a787a3a371537143717031 1 10 (136869301531349) box27686_31_gram2549 box27686_31_gram2550
private theorem box27686_31_gram2548_checked : box27686_31_gram2548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2547_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2548_run box27686_31_gram2548_left_eq box27686_31_gram2548_right_eq box27686_31_gram2549_checked box27686_31_gram2550_checked

private def box27686_31_gram2551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2547_right.bind (run row27686Orientation.signs 10 0x9740217363725031403132705371437132717031))).map Grid.toRows)
private def box27686_31_gram2551_run0 : Option (Grid 12) := box27686_31_gram2551_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2551_run0_eq : (box27686_31_gram2547_right.bind (run row27686Orientation.signs 10 0x9740217363725031403132705371437132717031)) = box27686_31_gram2551_run0 := by decide +kernel

private theorem box27686_31_gram2551_run : box27686_31_gram2547_right.bind (run row27686Orientation.signs 10 0x9740217363725031403132705371437132717031) = box27686_31_gram2551_run0 :=
  box27686_31_gram2551_run0_eq

private def box27686_31_gram2551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2551_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2551_left : Option (Grid 12) := box27686_31_gram2551_leftRows.map Grid.ofRows
private theorem box27686_31_gram2551_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2551_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2551_left := by decide +kernel

private def box27686_31_gram2551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2551_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2551_right : Option (Grid 12) := box27686_31_gram2551_rightRows.map Grid.ofRows
private theorem box27686_31_gram2551_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2551_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2551_right := by decide +kernel

private def box27686_31_gram2552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2551_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a59671a62186217621984086b996b8617596718621762184a021a09840974061a58493978382738073904387a1a05150314031a62184a061a581939873a2738073a6537653914363525371984084a743a787a380a3527375a182a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram2552_run0 : Option (Grid 12) := box27686_31_gram2552_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2552_run0_eq : (box27686_31_gram2551_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a59671a62186217621984086b996b8617596718621762184a021a09840974061a58493978382738073904387a1a05150314031a62184a061a581939873a2738073a6537653914363525371984084a743a787a380a3527375a182a1a471a371a051)) = box27686_31_gram2552_run0 := by decide +kernel

private def box27686_31_gram2552_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2552_run0.bind (run row27686Orientation.signs 21 0x826186b996b898b661a59671a62186217621984086b996b8617596718621762184a021a09840974061a5))).map Grid.toRows)
private def box27686_31_gram2552_run32 : Option (Grid 12) := box27686_31_gram2552_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2552_run32_eq : (box27686_31_gram2552_run0.bind (run row27686Orientation.signs 21 0x826186b996b898b661a59671a62186217621984086b996b8617596718621762184a021a09840974061a5)) = box27686_31_gram2552_run32 := by decide +kernel

private theorem box27686_31_gram2552_run : box27686_31_gram2551_left.bind (run row27686Orientation.signs 53 0x826186b996b898b661a59671a62186217621984086b996b8617596718621762184a021a09840974061a58493978382738073904387a1a05150314031a62184a061a581939873a2738073a6537653914363525371984084a743a787a380a3527375a182a1a471a371a051) = box27686_31_gram2552_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x826186b996b898b661a59671a62186217621984086b996b8617596718621762184a021a09840974061a58493978382738073904387a1a05150314031a62184a061a581939873a2738073a6537653914363525371984084a743a787a380a3527375a182a1a471a371a051 box27686_31_gram2552_run0_eq (box27686_31_gram2552_run32_eq)

def box27686_31_gram2552 : Tree 12 := .close 53 0x826186b996b898b661a59671a62186217621984086b996b8617596718621762184a021a09840974061a58493978382738073904387a1a05150314031a62184a061a581939873a2738073a6537653914363525371984084a743a787a380a3527375a182a1a471a371a051
private theorem box27686_31_gram2552_checked : box27686_31_gram2552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2551_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2552_run (by decide +kernel)

private def box27686_31_gram2553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2551_right.bind (run row27686Orientation.signs 32 0x96b898b6987396718621762121a0974086b996b861a5967587a381939873a27382739143904396719571a341a6218621762121a0974043a761a587a381939873827376539143a051a34150314031a621984084a743a761a587a3a2738073a653904363525371a34143a7527375a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2553_run0 : Option (Grid 12) := box27686_31_gram2553_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2553_run0_eq : (box27686_31_gram2551_right.bind (run row27686Orientation.signs 32 0x96b898b6987396718621762121a0974086b996b861a5967587a381939873a27382739143904396719571a341a6218621762121a0974043a761a587a381939873827376539143a051a34150314031a621984084a743a761a587a3a2738073a653904363525371a34143a7527375a182a1a471a371)) = box27686_31_gram2553_run0 := by decide +kernel

private def box27686_31_gram2553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2553_run0.bind (run row27686Orientation.signs 26 0x96b898b6987396718621762121a0974086b996b861a5967587a381939873a27382739143904396719571a341a6218621762121a0))).map Grid.toRows)
private def box27686_31_gram2553_run32 : Option (Grid 12) := box27686_31_gram2553_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2553_run32_eq : (box27686_31_gram2553_run0.bind (run row27686Orientation.signs 26 0x96b898b6987396718621762121a0974086b996b861a5967587a381939873a27382739143904396719571a341a6218621762121a0)) = box27686_31_gram2553_run32 := by decide +kernel

private theorem box27686_31_gram2553_run : box27686_31_gram2551_right.bind (run row27686Orientation.signs 58 0x96b898b6987396718621762121a0974086b996b861a5967587a381939873a27382739143904396719571a341a6218621762121a0974043a761a587a381939873827376539143a051a34150314031a621984084a743a761a587a3a2738073a653904363525371a34143a7527375a182a1a471a371) = box27686_31_gram2553_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x96b898b6987396718621762121a0974086b996b861a5967587a381939873a27382739143904396719571a341a6218621762121a0974043a761a587a381939873827376539143a051a34150314031a621984084a743a761a587a3a2738073a653904363525371a34143a7527375a182a1a471a371 box27686_31_gram2553_run0_eq (box27686_31_gram2553_run32_eq)

def box27686_31_gram2553 : Tree 12 := .close 58 0x96b898b6987396718621762121a0974086b996b861a5967587a381939873a27382739143904396719571a341a6218621762121a0974043a761a587a381939873827376539143a051a34150314031a621984084a743a761a587a3a2738073a653904363525371a34143a7527375a182a1a471a371
private theorem box27686_31_gram2553_checked : box27686_31_gram2553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2551_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2553_run (by decide +kernel)

def box27686_31_gram2551 : Tree 12 := .split 10 0x9740217363725031403132705371437132717031 1 10 (136869301531349) box27686_31_gram2552 box27686_31_gram2553
private theorem box27686_31_gram2551_checked : box27686_31_gram2551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2547_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2551_run box27686_31_gram2551_left_eq box27686_31_gram2551_right_eq box27686_31_gram2552_checked box27686_31_gram2553_checked

def box27686_31_gram2547 : Tree 12 := .split 3 0x75a1a4716371 3 7 (63243988010995) box27686_31_gram2548 box27686_31_gram2551
private theorem box27686_31_gram2547_checked : box27686_31_gram2547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2539_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2547_run box27686_31_gram2547_left_eq box27686_31_gram2547_right_eq box27686_31_gram2548_checked box27686_31_gram2551_checked

def box27686_31_gram2539 : Tree 12 := .split 0 0x0 1 7 (-84797596348971) box27686_31_gram2540 box27686_31_gram2547
theorem box27686_31_gram2539_checked : box27686_31_gram2539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2533_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2539_run box27686_31_gram2539_left_eq box27686_31_gram2539_right_eq box27686_31_gram2540_checked box27686_31_gram2547_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
