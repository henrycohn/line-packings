module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box10.Bounds

/-! # Gram checks for row 27758 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_10_gram49_run : box27758_10_gram29_right.bind (run row27758Orientation.signs 0 0x0) = box27758_10_gram29_right :=
  run_from_zero row27758Orientation.signs 0 box27758_10_gram29_right

private def box27758_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram29_right 0 0 1 9 (92036031765986) false).map Grid.toRows)
private def box27758_10_gram49_left : Option (Grid 12) := box27758_10_gram49_leftRows.map Grid.ofRows
private theorem box27758_10_gram49_left_eq : splitChild? row27758Orientation.signs box27758_10_gram29_right 0 0 1 9 (92036031765986) false = box27758_10_gram49_left := by decide +kernel

private def box27758_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram29_right 0 0 1 9 (92036031765986) true).map Grid.toRows)
private def box27758_10_gram49_right : Option (Grid 12) := box27758_10_gram49_rightRows.map Grid.ofRows
private theorem box27758_10_gram49_right_eq : splitChild? row27758Orientation.signs box27758_10_gram29_right 0 0 1 9 (92036031765986) true = box27758_10_gram49_right := by decide +kernel

private def box27758_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram49_left.bind (run row27758Orientation.signs 23 0xa1548491809150919540a49581938093609391539053534140319540439150919153905353414031954043915091))).map Grid.toRows)
private def box27758_10_gram50_run0 : Option (Grid 12) := box27758_10_gram50_run0Rows.map Grid.ofRows
private theorem box27758_10_gram50_run0_eq : (box27758_10_gram49_left.bind (run row27758Orientation.signs 23 0xa1548491809150919540a49581938093609391539053534140319540439150919153905353414031954043915091)) = box27758_10_gram50_run0 := by decide +kernel

private theorem box27758_10_gram50_run : box27758_10_gram49_left.bind (run row27758Orientation.signs 23 0xa1548491809150919540a49581938093609391539053534140319540439150919153905353414031954043915091) = box27758_10_gram50_run0 :=
  box27758_10_gram50_run0_eq

private def box27758_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram50_run0 0 0 4 6 (-51004867614646) false).map Grid.toRows)
private def box27758_10_gram50_left : Option (Grid 12) := box27758_10_gram50_leftRows.map Grid.ofRows
private theorem box27758_10_gram50_left_eq : splitChild? row27758Orientation.signs box27758_10_gram50_run0 0 0 4 6 (-51004867614646) false = box27758_10_gram50_left := by decide +kernel

private def box27758_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram50_run0 0 0 4 6 (-51004867614646) true).map Grid.toRows)
private def box27758_10_gram50_right : Option (Grid 12) := box27758_10_gram50_rightRows.map Grid.ofRows
private theorem box27758_10_gram50_right_eq : splitChild? row27758Orientation.signs box27758_10_gram50_run0 0 0 4 6 (-51004867614646) true = box27758_10_gram50_right := by decide +kernel

private def box27758_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram50_left.bind (run row27758Orientation.signs 32 0x85baa841b590a450b9a8a896a184a084a154b072a051a950a450a084a154a051a450a896a15470547591a051a950a4509764a154a051a450a154a051a4507620a1547054a051a450a1547591a051a450a154a051a450a495a154a950a495a062a95086946094a064a051))).map Grid.toRows)
private def box27758_10_gram51_run0 : Option (Grid 12) := box27758_10_gram51_run0Rows.map Grid.ofRows
private theorem box27758_10_gram51_run0_eq : (box27758_10_gram50_left.bind (run row27758Orientation.signs 32 0x85baa841b590a450b9a8a896a184a084a154b072a051a950a450a084a154a051a450a896a15470547591a051a950a4509764a154a051a450a154a051a4507620a1547054a051a450a1547591a051a450a154a051a450a495a154a950a495a062a95086946094a064a051)) = box27758_10_gram51_run0 := by decide +kernel

private def box27758_10_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram51_run0.bind (run row27758Orientation.signs 21 0x85baa841b590a450b9a8a896a184a084a154b072a051a950a450a084a154a051a450a896a15470547591))).map Grid.toRows)
private def box27758_10_gram51_run32 : Option (Grid 12) := box27758_10_gram51_run32Rows.map Grid.ofRows
private theorem box27758_10_gram51_run32_eq : (box27758_10_gram51_run0.bind (run row27758Orientation.signs 21 0x85baa841b590a450b9a8a896a184a084a154b072a051a950a450a084a154a051a450a896a15470547591)) = box27758_10_gram51_run32 := by decide +kernel

private theorem box27758_10_gram51_run : box27758_10_gram50_left.bind (run row27758Orientation.signs 53 0x85baa841b590a450b9a8a896a184a084a154b072a051a950a450a084a154a051a450a896a15470547591a051a950a4509764a154a051a450a154a051a4507620a1547054a051a450a1547591a051a450a154a051a450a495a154a950a495a062a95086946094a064a051) = box27758_10_gram51_run32 :=
  run_from_eq row27758Orientation.signs 32 21 0x85baa841b590a450b9a8a896a184a084a154b072a051a950a450a084a154a051a450a896a15470547591a051a950a4509764a154a051a450a154a051a4507620a1547054a051a450a1547591a051a450a154a051a450a495a154a950a495a062a95086946094a064a051 box27758_10_gram51_run0_eq (box27758_10_gram51_run32_eq)

private def box27758_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram51_run32 0 0 1 9 (74742753541606) false).map Grid.toRows)
private def box27758_10_gram51_left : Option (Grid 12) := box27758_10_gram51_leftRows.map Grid.ofRows
private theorem box27758_10_gram51_left_eq : splitChild? row27758Orientation.signs box27758_10_gram51_run32 0 0 1 9 (74742753541606) false = box27758_10_gram51_left := by decide +kernel

private def box27758_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram51_run32 0 0 1 9 (74742753541606) true).map Grid.toRows)
private def box27758_10_gram51_right : Option (Grid 12) := box27758_10_gram51_rightRows.map Grid.ofRows
private theorem box27758_10_gram51_right_eq : splitChild? row27758Orientation.signs box27758_10_gram51_run32 0 0 1 9 (74742753541606) true = box27758_10_gram51_right := by decide +kernel

private def box27758_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram51_left.bind (run row27758Orientation.signs 3 0x805353918091))).map Grid.toRows)
private def box27758_10_gram52_run0 : Option (Grid 12) := box27758_10_gram52_run0Rows.map Grid.ofRows
private theorem box27758_10_gram52_run0_eq : (box27758_10_gram51_left.bind (run row27758Orientation.signs 3 0x805353918091)) = box27758_10_gram52_run0 := by decide +kernel

private theorem box27758_10_gram52_run : box27758_10_gram51_left.bind (run row27758Orientation.signs 3 0x805353918091) = box27758_10_gram52_run0 :=
  box27758_10_gram52_run0_eq

def box27758_10_gram52 : Tree 12 := .close 3 0x805353918091
private theorem box27758_10_gram52_checked : box27758_10_gram52.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram51_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram52_run (by decide +kernel)

private def box27758_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram51_right.bind (run row27758Orientation.signs 2 0x90549583))).map Grid.toRows)
private def box27758_10_gram53_run0 : Option (Grid 12) := box27758_10_gram53_run0Rows.map Grid.ofRows
private theorem box27758_10_gram53_run0_eq : (box27758_10_gram51_right.bind (run row27758Orientation.signs 2 0x90549583)) = box27758_10_gram53_run0 := by decide +kernel

private theorem box27758_10_gram53_run : box27758_10_gram51_right.bind (run row27758Orientation.signs 2 0x90549583) = box27758_10_gram53_run0 :=
  box27758_10_gram53_run0_eq

def box27758_10_gram53 : Tree 12 := .close 2 0x90549583
private theorem box27758_10_gram53_checked : box27758_10_gram53.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram51_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram53_run (by decide +kernel)

def box27758_10_gram51 : Tree 12 := .split 53 0x85baa841b590a450b9a8a896a184a084a154b072a051a950a450a084a154a051a450a896a15470547591a051a950a4509764a154a051a450a154a051a4507620a1547054a051a450a1547591a051a450a154a051a450a495a154a950a495a062a95086946094a064a051 1 9 (74742753541606) box27758_10_gram52 box27758_10_gram53
private theorem box27758_10_gram51_checked : box27758_10_gram51.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram50_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram51_run box27758_10_gram51_left_eq box27758_10_gram51_right_eq box27758_10_gram52_checked box27758_10_gram53_checked

private def box27758_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram50_right.bind (run row27758Orientation.signs 10 0x325092535210213032505210213052a66594a051))).map Grid.toRows)
private def box27758_10_gram54_run0 : Option (Grid 12) := box27758_10_gram54_run0Rows.map Grid.ofRows
private theorem box27758_10_gram54_run0_eq : (box27758_10_gram50_right.bind (run row27758Orientation.signs 10 0x325092535210213032505210213052a66594a051)) = box27758_10_gram54_run0 := by decide +kernel

private theorem box27758_10_gram54_run : box27758_10_gram50_right.bind (run row27758Orientation.signs 10 0x325092535210213032505210213052a66594a051) = box27758_10_gram54_run0 :=
  box27758_10_gram54_run0_eq

private def box27758_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram54_run0 0 0 1 9 (74742753541606) false).map Grid.toRows)
private def box27758_10_gram54_left : Option (Grid 12) := box27758_10_gram54_leftRows.map Grid.ofRows
private theorem box27758_10_gram54_left_eq : splitChild? row27758Orientation.signs box27758_10_gram54_run0 0 0 1 9 (74742753541606) false = box27758_10_gram54_left := by decide +kernel

private def box27758_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram54_run0 0 0 1 9 (74742753541606) true).map Grid.toRows)
private def box27758_10_gram54_right : Option (Grid 12) := box27758_10_gram54_rightRows.map Grid.ofRows
private theorem box27758_10_gram54_right_eq : splitChild? row27758Orientation.signs box27758_10_gram54_run0 0 0 1 9 (74742753541606) true = box27758_10_gram54_right := by decide +kernel

private def box27758_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram54_left.bind (run row27758Orientation.signs 21 0x9054958385baa8968694b5848593849343915341a950954091539053a052539143915291509140912130))).map Grid.toRows)
private def box27758_10_gram55_run0 : Option (Grid 12) := box27758_10_gram55_run0Rows.map Grid.ofRows
private theorem box27758_10_gram55_run0_eq : (box27758_10_gram54_left.bind (run row27758Orientation.signs 21 0x9054958385baa8968694b5848593849343915341a950954091539053a052539143915291509140912130)) = box27758_10_gram55_run0 := by decide +kernel

private theorem box27758_10_gram55_run : box27758_10_gram54_left.bind (run row27758Orientation.signs 21 0x9054958385baa8968694b5848593849343915341a950954091539053a052539143915291509140912130) = box27758_10_gram55_run0 :=
  box27758_10_gram55_run0_eq

def box27758_10_gram55 : Tree 12 := .close 21 0x9054958385baa8968694b5848593849343915341a950954091539053a052539143915291509140912130
private theorem box27758_10_gram55_checked : box27758_10_gram55.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram54_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram55_run (by decide +kernel)

private def box27758_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram54_right.bind (run row27758Orientation.signs 32 0xa896325021305210a49573645273a9503250213052105273a0527632a051325021305210a29682967364a15452737632a950925032502130a49573645273a0527632a0515231325021305231325021305210527332509540213073208694b5847364705452739053763275918491978185415341403132508230732052107364705481937591439180915091978197412130))).map Grid.toRows)
private def box27758_10_gram56_run0 : Option (Grid 12) := box27758_10_gram56_run0Rows.map Grid.ofRows
private theorem box27758_10_gram56_run0_eq : (box27758_10_gram54_right.bind (run row27758Orientation.signs 32 0xa896325021305210a49573645273a9503250213052105273a0527632a051325021305210a29682967364a15452737632a950925032502130a49573645273a0527632a0515231325021305231325021305210527332509540213073208694b5847364705452739053763275918491978185415341403132508230732052107364705481937591439180915091978197412130)) = box27758_10_gram56_run0 := by decide +kernel

private def box27758_10_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram56_run0.bind (run row27758Orientation.signs 32 0xa896325021305210a49573645273a9503250213052105273a0527632a051325021305210a29682967364a15452737632a950925032502130a49573645273a0527632a0515231325021305231325021305210))).map Grid.toRows)
private def box27758_10_gram56_run32 : Option (Grid 12) := box27758_10_gram56_run32Rows.map Grid.ofRows
private theorem box27758_10_gram56_run32_eq : (box27758_10_gram56_run0.bind (run row27758Orientation.signs 32 0xa896325021305210a49573645273a9503250213052105273a0527632a051325021305210a29682967364a15452737632a950925032502130a49573645273a0527632a0515231325021305231325021305210)) = box27758_10_gram56_run32 := by decide +kernel

private def box27758_10_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram56_run32.bind (run row27758Orientation.signs 9 0xa896325021305210a49573645273a9503250))).map Grid.toRows)
private def box27758_10_gram56_run64 : Option (Grid 12) := box27758_10_gram56_run64Rows.map Grid.ofRows
private theorem box27758_10_gram56_run64_eq : (box27758_10_gram56_run32.bind (run row27758Orientation.signs 9 0xa896325021305210a49573645273a9503250)) = box27758_10_gram56_run64 := by decide +kernel

private theorem box27758_10_gram56_run : box27758_10_gram54_right.bind (run row27758Orientation.signs 73 0xa896325021305210a49573645273a9503250213052105273a0527632a051325021305210a29682967364a15452737632a950925032502130a49573645273a0527632a0515231325021305231325021305210527332509540213073208694b5847364705452739053763275918491978185415341403132508230732052107364705481937591439180915091978197412130) = box27758_10_gram56_run64 :=
  run_from_eq row27758Orientation.signs 32 41 0xa896325021305210a49573645273a9503250213052105273a0527632a051325021305210a29682967364a15452737632a950925032502130a49573645273a0527632a0515231325021305231325021305210527332509540213073208694b5847364705452739053763275918491978185415341403132508230732052107364705481937591439180915091978197412130 box27758_10_gram56_run0_eq (run_from_eq row27758Orientation.signs 32 9 0xa896325021305210a49573645273a9503250213052105273a0527632a051325021305210a29682967364a15452737632a950925032502130a49573645273a0527632a0515231325021305231325021305210 box27758_10_gram56_run32_eq (box27758_10_gram56_run64_eq))

private def box27758_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram56_run64 0 0 4 6 (-39801524007494) false).map Grid.toRows)
private def box27758_10_gram56_left : Option (Grid 12) := box27758_10_gram56_leftRows.map Grid.ofRows
private theorem box27758_10_gram56_left_eq : splitChild? row27758Orientation.signs box27758_10_gram56_run64 0 0 4 6 (-39801524007494) false = box27758_10_gram56_left := by decide +kernel

private def box27758_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram56_run64 0 0 4 6 (-39801524007494) true).map Grid.toRows)
private def box27758_10_gram56_right : Option (Grid 12) := box27758_10_gram56_rightRows.map Grid.ofRows
private theorem box27758_10_gram56_right_eq : splitChild? row27758Orientation.signs box27758_10_gram56_run64 0 0 4 6 (-39801524007494) true = box27758_10_gram56_right := by decide +kernel

private def box27758_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram56_left.bind (run row27758Orientation.signs 32 0x85a686a565a3a852a3523250521085baa398a896a29682965273a95092503250213073205210736470545273a06276327591a0513250654021305210a9868694609497647364a15452737632325021305210))).map Grid.toRows)
private def box27758_10_gram57_run0 : Option (Grid 12) := box27758_10_gram57_run0Rows.map Grid.ofRows
private theorem box27758_10_gram57_run0_eq : (box27758_10_gram56_left.bind (run row27758Orientation.signs 32 0x85a686a565a3a852a3523250521085baa398a896a29682965273a95092503250213073205210736470545273a06276327591a0513250654021305210a9868694609497647364a15452737632325021305210)) = box27758_10_gram57_run0 := by decide +kernel

private def box27758_10_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram57_run0.bind (run row27758Orientation.signs 9 0x85a686a565a3a852a3523250521085baa398))).map Grid.toRows)
private def box27758_10_gram57_run32 : Option (Grid 12) := box27758_10_gram57_run32Rows.map Grid.ofRows
private theorem box27758_10_gram57_run32_eq : (box27758_10_gram57_run0.bind (run row27758Orientation.signs 9 0x85a686a565a3a852a3523250521085baa398)) = box27758_10_gram57_run32 := by decide +kernel

private theorem box27758_10_gram57_run : box27758_10_gram56_left.bind (run row27758Orientation.signs 41 0x85a686a565a3a852a3523250521085baa398a896a29682965273a95092503250213073205210736470545273a06276327591a0513250654021305210a9868694609497647364a15452737632325021305210) = box27758_10_gram57_run32 :=
  run_from_eq row27758Orientation.signs 32 9 0x85a686a565a3a852a3523250521085baa398a896a29682965273a95092503250213073205210736470545273a06276327591a0513250654021305210a9868694609497647364a15452737632325021305210 box27758_10_gram57_run0_eq (box27758_10_gram57_run32_eq)

def box27758_10_gram57 : Tree 12 := .close 41 0x85a686a565a3a852a3523250521085baa398a896a29682965273a95092503250213073205210736470545273a06276327591a0513250654021305210a9868694609497647364a15452737632325021305210
private theorem box27758_10_gram57_checked : box27758_10_gram57.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram56_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram57_run (by decide +kernel)

private def box27758_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram56_right.bind (run row27758Orientation.signs 9 0x41a5a182a2968296a4868694926442634281))).map Grid.toRows)
private def box27758_10_gram58_run0 : Option (Grid 12) := box27758_10_gram58_run0Rows.map Grid.ofRows
private theorem box27758_10_gram58_run0_eq : (box27758_10_gram56_right.bind (run row27758Orientation.signs 9 0x41a5a182a2968296a4868694926442634281)) = box27758_10_gram58_run0 := by decide +kernel

private theorem box27758_10_gram58_run : box27758_10_gram56_right.bind (run row27758Orientation.signs 9 0x41a5a182a2968296a4868694926442634281) = box27758_10_gram58_run0 :=
  box27758_10_gram58_run0_eq

def box27758_10_gram58 : Tree 12 := .close 9 0x41a5a182a2968296a4868694926442634281
private theorem box27758_10_gram58_checked : box27758_10_gram58.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram56_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram58_run (by decide +kernel)

def box27758_10_gram56 : Tree 12 := .split 73 0xa896325021305210a49573645273a9503250213052105273a0527632a051325021305210a29682967364a15452737632a950925032502130a49573645273a0527632a0515231325021305231325021305210527332509540213073208694b5847364705452739053763275918491978185415341403132508230732052107364705481937591439180915091978197412130 4 6 (-39801524007494) box27758_10_gram57 box27758_10_gram58
private theorem box27758_10_gram56_checked : box27758_10_gram56.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram54_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram56_run box27758_10_gram56_left_eq box27758_10_gram56_right_eq box27758_10_gram57_checked box27758_10_gram58_checked

def box27758_10_gram54 : Tree 12 := .split 10 0x325092535210213032505210213052a66594a051 1 9 (74742753541606) box27758_10_gram55 box27758_10_gram56
private theorem box27758_10_gram54_checked : box27758_10_gram54.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram50_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram54_run box27758_10_gram54_left_eq box27758_10_gram54_right_eq box27758_10_gram55_checked box27758_10_gram56_checked

def box27758_10_gram50 : Tree 12 := .split 23 0xa1548491809150919540a49581938093609391539053534140319540439150919153905353414031954043915091 4 6 (-51004867614646) box27758_10_gram51 box27758_10_gram54
private theorem box27758_10_gram50_checked : box27758_10_gram50.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram49_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram50_run box27758_10_gram50_left_eq box27758_10_gram50_right_eq box27758_10_gram51_checked box27758_10_gram54_checked

private def box27758_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram49_right.bind (run row27758Orientation.signs 1 0x6194))).map Grid.toRows)
private def box27758_10_gram59_run0 : Option (Grid 12) := box27758_10_gram59_run0Rows.map Grid.ofRows
private theorem box27758_10_gram59_run0_eq : (box27758_10_gram49_right.bind (run row27758Orientation.signs 1 0x6194)) = box27758_10_gram59_run0 := by decide +kernel

private theorem box27758_10_gram59_run : box27758_10_gram49_right.bind (run row27758Orientation.signs 1 0x6194) = box27758_10_gram59_run0 :=
  box27758_10_gram59_run0_eq

private def box27758_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram59_run0 0 0 4 6 (-51004867614646) false).map Grid.toRows)
private def box27758_10_gram59_left : Option (Grid 12) := box27758_10_gram59_leftRows.map Grid.ofRows
private theorem box27758_10_gram59_left_eq : splitChild? row27758Orientation.signs box27758_10_gram59_run0 0 0 4 6 (-51004867614646) false = box27758_10_gram59_left := by decide +kernel

private def box27758_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram59_run0 0 0 4 6 (-51004867614646) true).map Grid.toRows)
private def box27758_10_gram59_right : Option (Grid 12) := box27758_10_gram59_rightRows.map Grid.ofRows
private theorem box27758_10_gram59_right_eq : splitChild? row27758Orientation.signs box27758_10_gram59_run0 0 0 4 6 (-51004867614646) true = box27758_10_gram59_right := by decide +kernel

private theorem box27758_10_gram60_run : box27758_10_gram59_left.bind (run row27758Orientation.signs 0 0x0) = box27758_10_gram59_left :=
  run_from_zero row27758Orientation.signs 0 box27758_10_gram59_left

private def box27758_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram59_left 0 0 1 9 (111338639490784) false).map Grid.toRows)
private def box27758_10_gram60_left : Option (Grid 12) := box27758_10_gram60_leftRows.map Grid.ofRows
private theorem box27758_10_gram60_left_eq : splitChild? row27758Orientation.signs box27758_10_gram59_left 0 0 1 9 (111338639490784) false = box27758_10_gram60_left := by decide +kernel

private def box27758_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram59_left 0 0 1 9 (111338639490784) true).map Grid.toRows)
private def box27758_10_gram60_right : Option (Grid 12) := box27758_10_gram60_rightRows.map Grid.ofRows
private theorem box27758_10_gram60_right_eq : splitChild? row27758Orientation.signs box27758_10_gram59_left 0 0 1 9 (111338639490784) true = box27758_10_gram60_right := by decide +kernel

private def box27758_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram60_left.bind (run row27758Orientation.signs 20 0x70948593905380919540762060949053954070549053759197815341403181934391509197419541))).map Grid.toRows)
private def box27758_10_gram61_run0 : Option (Grid 12) := box27758_10_gram61_run0Rows.map Grid.ofRows
private theorem box27758_10_gram61_run0_eq : (box27758_10_gram60_left.bind (run row27758Orientation.signs 20 0x70948593905380919540762060949053954070549053759197815341403181934391509197419541)) = box27758_10_gram61_run0 := by decide +kernel

private theorem box27758_10_gram61_run : box27758_10_gram60_left.bind (run row27758Orientation.signs 20 0x70948593905380919540762060949053954070549053759197815341403181934391509197419541) = box27758_10_gram61_run0 :=
  box27758_10_gram61_run0_eq

private def box27758_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram61_run0 0 0 4 6 (-62208211221798) false).map Grid.toRows)
private def box27758_10_gram61_left : Option (Grid 12) := box27758_10_gram61_leftRows.map Grid.ofRows
private theorem box27758_10_gram61_left_eq : splitChild? row27758Orientation.signs box27758_10_gram61_run0 0 0 4 6 (-62208211221798) false = box27758_10_gram61_left := by decide +kernel

private def box27758_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram61_run0 0 0 4 6 (-62208211221798) true).map Grid.toRows)
private def box27758_10_gram61_right : Option (Grid 12) := box27758_10_gram61_rightRows.map Grid.ofRows
private theorem box27758_10_gram61_right_eq : splitChild? row27758Orientation.signs box27758_10_gram61_run0 0 0 4 6 (-62208211221798) true = box27758_10_gram61_right := by decide +kernel

private def box27758_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram61_left.bind (run row27758Orientation.signs 32 0xa398a896a29682968695a184a0846574a064a154527392537632a950a4503250a08473645273a0527632a4503250a2967364527392537632a051a841a950a4503250a495a16565747364527352637632a0513250a165657473645273526376323250657473645273526376323250657473645273526376323250657452735263759197413250719465749764736452735263759132507620719470946574976473645273759197413250762052a6719470946574976473647054a06275915261216065407620619460949764))).map Grid.toRows)
private def box27758_10_gram62_run0 : Option (Grid 12) := box27758_10_gram62_run0Rows.map Grid.ofRows
private theorem box27758_10_gram62_run0_eq : (box27758_10_gram61_left.bind (run row27758Orientation.signs 32 0xa398a896a29682968695a184a0846574a064a154527392537632a950a4503250a08473645273a0527632a4503250a2967364527392537632a051a841a950a4503250a495a16565747364527352637632a0513250a165657473645273526376323250657473645273526376323250657473645273526376323250657452735263759197413250719465749764736452735263759132507620719470946574976473645273759197413250762052a6719470946574976473647054a06275915261216065407620619460949764)) = box27758_10_gram62_run0 := by decide +kernel

private def box27758_10_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram62_run0.bind (run row27758Orientation.signs 32 0xa398a896a29682968695a184a0846574a064a154527392537632a950a4503250a08473645273a0527632a4503250a2967364527392537632a051a841a950a4503250a495a16565747364527352637632a0513250a165657473645273526376323250657473645273526376323250657473645273526376323250657452735263759197413250719465749764))).map Grid.toRows)
private def box27758_10_gram62_run32 : Option (Grid 12) := box27758_10_gram62_run32Rows.map Grid.ofRows
private theorem box27758_10_gram62_run32_eq : (box27758_10_gram62_run0.bind (run row27758Orientation.signs 32 0xa398a896a29682968695a184a0846574a064a154527392537632a950a4503250a08473645273a0527632a4503250a2967364527392537632a051a841a950a4503250a495a16565747364527352637632a0513250a165657473645273526376323250657473645273526376323250657473645273526376323250657452735263759197413250719465749764)) = box27758_10_gram62_run32 := by decide +kernel

private def box27758_10_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram62_run32.bind (run row27758Orientation.signs 32 0xa398a896a29682968695a184a0846574a064a154527392537632a950a4503250a08473645273a0527632a4503250a2967364527392537632a051a841a950a4503250a495a165657473645273))).map Grid.toRows)
private def box27758_10_gram62_run64 : Option (Grid 12) := box27758_10_gram62_run64Rows.map Grid.ofRows
private theorem box27758_10_gram62_run64_eq : (box27758_10_gram62_run32.bind (run row27758Orientation.signs 32 0xa398a896a29682968695a184a0846574a064a154527392537632a950a4503250a08473645273a0527632a4503250a2967364527392537632a051a841a950a4503250a495a165657473645273)) = box27758_10_gram62_run64 := by decide +kernel

private def box27758_10_gram62_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram62_run64.bind (run row27758Orientation.signs 6 0xa398a896a29682968695a184))).map Grid.toRows)
private def box27758_10_gram62_run96 : Option (Grid 12) := box27758_10_gram62_run96Rows.map Grid.ofRows
private theorem box27758_10_gram62_run96_eq : (box27758_10_gram62_run64.bind (run row27758Orientation.signs 6 0xa398a896a29682968695a184)) = box27758_10_gram62_run96 := by decide +kernel

private theorem box27758_10_gram62_run : box27758_10_gram61_left.bind (run row27758Orientation.signs 102 0xa398a896a29682968695a184a0846574a064a154527392537632a950a4503250a08473645273a0527632a4503250a2967364527392537632a051a841a950a4503250a495a16565747364527352637632a0513250a165657473645273526376323250657473645273526376323250657473645273526376323250657452735263759197413250719465749764736452735263759132507620719470946574976473645273759197413250762052a6719470946574976473647054a06275915261216065407620619460949764) = box27758_10_gram62_run96 :=
  run_from_eq row27758Orientation.signs 32 70 0xa398a896a29682968695a184a0846574a064a154527392537632a950a4503250a08473645273a0527632a4503250a2967364527392537632a051a841a950a4503250a495a16565747364527352637632a0513250a165657473645273526376323250657473645273526376323250657473645273526376323250657452735263759197413250719465749764736452735263759132507620719470946574976473645273759197413250762052a6719470946574976473647054a06275915261216065407620619460949764 box27758_10_gram62_run0_eq (run_from_eq row27758Orientation.signs 32 38 0xa398a896a29682968695a184a0846574a064a154527392537632a950a4503250a08473645273a0527632a4503250a2967364527392537632a051a841a950a4503250a495a16565747364527352637632a0513250a165657473645273526376323250657473645273526376323250657473645273526376323250657452735263759197413250719465749764 box27758_10_gram62_run32_eq (run_from_eq row27758Orientation.signs 32 6 0xa398a896a29682968695a184a0846574a064a154527392537632a950a4503250a08473645273a0527632a4503250a2967364527392537632a051a841a950a4503250a495a165657473645273 box27758_10_gram62_run64_eq (box27758_10_gram62_run96_eq)))

private def box27758_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram62_run96 0 0 1 9 (101687335628385) false).map Grid.toRows)
private def box27758_10_gram62_left : Option (Grid 12) := box27758_10_gram62_leftRows.map Grid.ofRows
private theorem box27758_10_gram62_left_eq : splitChild? row27758Orientation.signs box27758_10_gram62_run96 0 0 1 9 (101687335628385) false = box27758_10_gram62_left := by decide +kernel

private def box27758_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram62_run96 0 0 1 9 (101687335628385) true).map Grid.toRows)
private def box27758_10_gram62_right : Option (Grid 12) := box27758_10_gram62_rightRows.map Grid.ofRows
private theorem box27758_10_gram62_right_eq : splitChild? row27758Orientation.signs box27758_10_gram62_run96 0 0 1 9 (101687335628385) true = box27758_10_gram62_right := by decide +kernel

private def box27758_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram62_left.bind (run row27758Orientation.signs 19 0xa08480a38493a083805385a2a352a052849153914391809150914091a481a8419541a4503250))).map Grid.toRows)
private def box27758_10_gram63_run0 : Option (Grid 12) := box27758_10_gram63_run0Rows.map Grid.ofRows
private theorem box27758_10_gram63_run0_eq : (box27758_10_gram62_left.bind (run row27758Orientation.signs 19 0xa08480a38493a083805385a2a352a052849153914391809150914091a481a8419541a4503250)) = box27758_10_gram63_run0 := by decide +kernel

private theorem box27758_10_gram63_run : box27758_10_gram62_left.bind (run row27758Orientation.signs 19 0xa08480a38493a083805385a2a352a052849153914391809150914091a481a8419541a4503250) = box27758_10_gram63_run0 :=
  box27758_10_gram63_run0_eq

def box27758_10_gram63 : Tree 12 := .close 19 0xa08480a38493a083805385a2a352a052849153914391809150914091a481a8419541a4503250
private theorem box27758_10_gram63_checked : box27758_10_gram63.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram62_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram63_run (by decide +kernel)

private def box27758_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram62_right.bind (run row27758Orientation.signs 11 0x64a3a483a85385a2a352849153914391a8419541a450))).map Grid.toRows)
private def box27758_10_gram64_run0 : Option (Grid 12) := box27758_10_gram64_run0Rows.map Grid.ofRows
private theorem box27758_10_gram64_run0_eq : (box27758_10_gram62_right.bind (run row27758Orientation.signs 11 0x64a3a483a85385a2a352849153914391a8419541a450)) = box27758_10_gram64_run0 := by decide +kernel

private theorem box27758_10_gram64_run : box27758_10_gram62_right.bind (run row27758Orientation.signs 11 0x64a3a483a85385a2a352849153914391a8419541a450) = box27758_10_gram64_run0 :=
  box27758_10_gram64_run0_eq

def box27758_10_gram64 : Tree 12 := .close 11 0x64a3a483a85385a2a352849153914391a8419541a450
private theorem box27758_10_gram64_checked : box27758_10_gram64.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram62_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram64_run (by decide +kernel)

def box27758_10_gram62 : Tree 12 := .split 102 0xa398a896a29682968695a184a0846574a064a154527392537632a950a4503250a08473645273a0527632a4503250a2967364527392537632a051a841a950a4503250a495a16565747364527352637632a0513250a165657473645273526376323250657473645273526376323250657473645273526376323250657452735263759197413250719465749764736452735263759132507620719470946574976473645273759197413250762052a6719470946574976473647054a06275915261216065407620619460949764 1 9 (101687335628385) box27758_10_gram63 box27758_10_gram64
private theorem box27758_10_gram62_checked : box27758_10_gram62.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram61_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram62_run box27758_10_gram62_left_eq box27758_10_gram62_right_eq box27758_10_gram63_checked box27758_10_gram64_checked

private def box27758_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram61_right.bind (run row27758Orientation.signs 2 0x65406094))).map Grid.toRows)
private def box27758_10_gram65_run0 : Option (Grid 12) := box27758_10_gram65_run0Rows.map Grid.ofRows
private theorem box27758_10_gram65_run0_eq : (box27758_10_gram61_right.bind (run row27758Orientation.signs 2 0x65406094)) = box27758_10_gram65_run0 := by decide +kernel

private theorem box27758_10_gram65_run : box27758_10_gram61_right.bind (run row27758Orientation.signs 2 0x65406094) = box27758_10_gram65_run0 :=
  box27758_10_gram65_run0_eq

private def box27758_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram65_run0 0 0 1 9 (101687335628385) false).map Grid.toRows)
private def box27758_10_gram65_left : Option (Grid 12) := box27758_10_gram65_leftRows.map Grid.ofRows
private theorem box27758_10_gram65_left_eq : splitChild? row27758Orientation.signs box27758_10_gram65_run0 0 0 1 9 (101687335628385) false = box27758_10_gram65_left := by decide +kernel

private def box27758_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram65_run0 0 0 1 9 (101687335628385) true).map Grid.toRows)
private def box27758_10_gram65_right : Option (Grid 12) := box27758_10_gram65_rightRows.map Grid.ofRows
private theorem box27758_10_gram65_right_eq : splitChild? row27758Orientation.signs box27758_10_gram65_run0 0 0 1 9 (101687335628385) true = box27758_10_gram65_right := by decide +kernel

private def box27758_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram65_left.bind (run row27758Orientation.signs 27 0x40a5a085a0848593a0628091a841a450a16560949053a0628491a061534140316540a495a16565946194609481934391509140919541))).map Grid.toRows)
private def box27758_10_gram66_run0 : Option (Grid 12) := box27758_10_gram66_run0Rows.map Grid.ofRows
private theorem box27758_10_gram66_run0_eq : (box27758_10_gram65_left.bind (run row27758Orientation.signs 27 0x40a5a085a0848593a0628091a841a450a16560949053a0628491a061534140316540a495a16565946194609481934391509140919541)) = box27758_10_gram66_run0 := by decide +kernel

private theorem box27758_10_gram66_run : box27758_10_gram65_left.bind (run row27758Orientation.signs 27 0x40a5a085a0848593a0628091a841a450a16560949053a0628491a061534140316540a495a16565946194609481934391509140919541) = box27758_10_gram66_run0 :=
  box27758_10_gram66_run0_eq

def box27758_10_gram66 : Tree 12 := .close 27 0x40a5a085a0848593a0628091a841a450a16560949053a0628491a061534140316540a495a16565946194609481934391509140919541
private theorem box27758_10_gram66_checked : box27758_10_gram66.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram65_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram66_run (by decide +kernel)

private def box27758_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram65_right.bind (run row27758Orientation.signs 27 0x60a5a0856094a084a064a061a841a4506540a495a16585936593a062a0615341a1656594639461948491439180915091409195419031))).map Grid.toRows)
private def box27758_10_gram67_run0 : Option (Grid 12) := box27758_10_gram67_run0Rows.map Grid.ofRows
private theorem box27758_10_gram67_run0_eq : (box27758_10_gram65_right.bind (run row27758Orientation.signs 27 0x60a5a0856094a084a064a061a841a4506540a495a16585936593a062a0615341a1656594639461948491439180915091409195419031)) = box27758_10_gram67_run0 := by decide +kernel

private theorem box27758_10_gram67_run : box27758_10_gram65_right.bind (run row27758Orientation.signs 27 0x60a5a0856094a084a064a061a841a4506540a495a16585936593a062a0615341a1656594639461948491439180915091409195419031) = box27758_10_gram67_run0 :=
  box27758_10_gram67_run0_eq

def box27758_10_gram67 : Tree 12 := .close 27 0x60a5a0856094a084a064a061a841a4506540a495a16585936593a062a0615341a1656594639461948491439180915091409195419031
private theorem box27758_10_gram67_checked : box27758_10_gram67.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram65_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram67_run (by decide +kernel)

def box27758_10_gram65 : Tree 12 := .split 2 0x65406094 1 9 (101687335628385) box27758_10_gram66 box27758_10_gram67
private theorem box27758_10_gram65_checked : box27758_10_gram65.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram61_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram65_run box27758_10_gram65_left_eq box27758_10_gram65_right_eq box27758_10_gram66_checked box27758_10_gram67_checked

def box27758_10_gram61 : Tree 12 := .split 20 0x70948593905380919540762060949053954070549053759197815341403181934391509197419541 4 6 (-62208211221798) box27758_10_gram62 box27758_10_gram65
private theorem box27758_10_gram61_checked : box27758_10_gram61.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram60_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram61_run box27758_10_gram61_left_eq box27758_10_gram61_right_eq box27758_10_gram62_checked box27758_10_gram65_checked

private def box27758_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram60_right.bind (run row27758Orientation.signs 11 0xa0626053609465938541534140318193439150919541))).map Grid.toRows)
private def box27758_10_gram68_run0 : Option (Grid 12) := box27758_10_gram68_run0Rows.map Grid.ofRows
private theorem box27758_10_gram68_run0_eq : (box27758_10_gram60_right.bind (run row27758Orientation.signs 11 0xa0626053609465938541534140318193439150919541)) = box27758_10_gram68_run0 := by decide +kernel

private theorem box27758_10_gram68_run : box27758_10_gram60_right.bind (run row27758Orientation.signs 11 0xa0626053609465938541534140318193439150919541) = box27758_10_gram68_run0 :=
  box27758_10_gram68_run0_eq

private def box27758_10_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram68_run0 0 0 4 6 (-62208211221798) false).map Grid.toRows)
private def box27758_10_gram68_left : Option (Grid 12) := box27758_10_gram68_leftRows.map Grid.ofRows
private theorem box27758_10_gram68_left_eq : splitChild? row27758Orientation.signs box27758_10_gram68_run0 0 0 4 6 (-62208211221798) false = box27758_10_gram68_left := by decide +kernel

private def box27758_10_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram68_run0 0 0 4 6 (-62208211221798) true).map Grid.toRows)
private def box27758_10_gram68_right : Option (Grid 12) := box27758_10_gram68_rightRows.map Grid.ofRows
private theorem box27758_10_gram68_right_eq : splitChild? row27758Orientation.signs box27758_10_gram68_run0 0 0 4 6 (-62208211221798) true = box27758_10_gram68_right := by decide +kernel

private def box27758_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram68_left.bind (run row27758Orientation.signs 1 0x6540))).map Grid.toRows)
private def box27758_10_gram69_run0 : Option (Grid 12) := box27758_10_gram69_run0Rows.map Grid.ofRows
private theorem box27758_10_gram69_run0_eq : (box27758_10_gram68_left.bind (run row27758Orientation.signs 1 0x6540)) = box27758_10_gram69_run0 := by decide +kernel

private theorem box27758_10_gram69_run : box27758_10_gram68_left.bind (run row27758Orientation.signs 1 0x6540) = box27758_10_gram69_run0 :=
  box27758_10_gram69_run0_eq

private def box27758_10_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram69_run0 0 0 1 9 (120989943353183) false).map Grid.toRows)
private def box27758_10_gram69_left : Option (Grid 12) := box27758_10_gram69_leftRows.map Grid.ofRows
private theorem box27758_10_gram69_left_eq : splitChild? row27758Orientation.signs box27758_10_gram69_run0 0 0 1 9 (120989943353183) false = box27758_10_gram69_left := by decide +kernel

private def box27758_10_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram69_run0 0 0 1 9 (120989943353183) true).map Grid.toRows)
private def box27758_10_gram69_right : Option (Grid 12) := box27758_10_gram69_rightRows.map Grid.ofRows
private theorem box27758_10_gram69_right_eq : splitChild? row27758Orientation.signs box27758_10_gram69_run0 0 0 1 9 (120989943353183) true = box27758_10_gram69_right := by decide +kernel

private def box27758_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram69_left.bind (run row27758Orientation.signs 31 0x60a5a085a084a06280915091a061a8418490a4506540a1656094859365939053a0628091a061534140316540a495a1656194609481934391509195419031))).map Grid.toRows)
private def box27758_10_gram70_run0 : Option (Grid 12) := box27758_10_gram70_run0Rows.map Grid.ofRows
private theorem box27758_10_gram70_run0_eq : (box27758_10_gram69_left.bind (run row27758Orientation.signs 31 0x60a5a085a084a06280915091a061a8418490a4506540a1656094859365939053a0628091a061534140316540a495a1656194609481934391509195419031)) = box27758_10_gram70_run0 := by decide +kernel

private theorem box27758_10_gram70_run : box27758_10_gram69_left.bind (run row27758Orientation.signs 31 0x60a5a085a084a06280915091a061a8418490a4506540a1656094859365939053a0628091a061534140316540a495a1656194609481934391509195419031) = box27758_10_gram70_run0 :=
  box27758_10_gram70_run0_eq

def box27758_10_gram70 : Tree 12 := .close 31 0x60a5a085a084a06280915091a061a8418490a4506540a1656094859365939053a0628091a061534140316540a495a1656194609481934391509195419031
private theorem box27758_10_gram70_checked : box27758_10_gram70.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram69_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram70_run (by decide +kernel)

private def box27758_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram69_right.bind (run row27758Orientation.signs 26 0x60a5a085a084a061a841a4506540a165609485936593a0628091a061654153414031a495a1656194609484914391509195419031))).map Grid.toRows)
private def box27758_10_gram71_run0 : Option (Grid 12) := box27758_10_gram71_run0Rows.map Grid.ofRows
private theorem box27758_10_gram71_run0_eq : (box27758_10_gram69_right.bind (run row27758Orientation.signs 26 0x60a5a085a084a061a841a4506540a165609485936593a0628091a061654153414031a495a1656194609484914391509195419031)) = box27758_10_gram71_run0 := by decide +kernel

private theorem box27758_10_gram71_run : box27758_10_gram69_right.bind (run row27758Orientation.signs 26 0x60a5a085a084a061a841a4506540a165609485936593a0628091a061654153414031a495a1656194609484914391509195419031) = box27758_10_gram71_run0 :=
  box27758_10_gram71_run0_eq

def box27758_10_gram71 : Tree 12 := .close 26 0x60a5a085a084a061a841a4506540a165609485936593a0628091a061654153414031a495a1656194609484914391509195419031
private theorem box27758_10_gram71_checked : box27758_10_gram71.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram69_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram71_run (by decide +kernel)

def box27758_10_gram69 : Tree 12 := .split 1 0x6540 1 9 (120989943353183) box27758_10_gram70 box27758_10_gram71
private theorem box27758_10_gram69_checked : box27758_10_gram69.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram68_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram69_run box27758_10_gram69_left_eq box27758_10_gram69_right_eq box27758_10_gram70_checked box27758_10_gram71_checked

private def box27758_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram68_right.bind (run row27758Orientation.signs 32 0x60a5a085a0655064605465a385baa398a98686a5a365a861a950a84065406593a0628091a061a341534150414031a4504396a495a1656053a062a061a351a9506540a165869463946094b584618485936593849390536053a06153415041403165404396a16586946394619460946540))).map Grid.toRows)
private def box27758_10_gram72_run0 : Option (Grid 12) := box27758_10_gram72_run0Rows.map Grid.ofRows
private theorem box27758_10_gram72_run0_eq : (box27758_10_gram68_right.bind (run row27758Orientation.signs 32 0x60a5a085a0655064605465a385baa398a98686a5a365a861a950a84065406593a0628091a061a341534150414031a4504396a495a1656053a062a061a351a9506540a165869463946094b584618485936593849390536053a06153415041403165404396a16586946394619460946540)) = box27758_10_gram72_run0 := by decide +kernel

private def box27758_10_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram72_run0.bind (run row27758Orientation.signs 24 0x60a5a085a0655064605465a385baa398a98686a5a365a861a950a84065406593a0628091a061a341534150414031a450))).map Grid.toRows)
private def box27758_10_gram72_run32 : Option (Grid 12) := box27758_10_gram72_run32Rows.map Grid.ofRows
private theorem box27758_10_gram72_run32_eq : (box27758_10_gram72_run0.bind (run row27758Orientation.signs 24 0x60a5a085a0655064605465a385baa398a98686a5a365a861a950a84065406593a0628091a061a341534150414031a450)) = box27758_10_gram72_run32 := by decide +kernel

private theorem box27758_10_gram72_run : box27758_10_gram68_right.bind (run row27758Orientation.signs 56 0x60a5a085a0655064605465a385baa398a98686a5a365a861a950a84065406593a0628091a061a341534150414031a4504396a495a1656053a062a061a351a9506540a165869463946094b584618485936593849390536053a06153415041403165404396a16586946394619460946540) = box27758_10_gram72_run32 :=
  run_from_eq row27758Orientation.signs 32 24 0x60a5a085a0655064605465a385baa398a98686a5a365a861a950a84065406593a0628091a061a341534150414031a4504396a495a1656053a062a061a351a9506540a165869463946094b584618485936593849390536053a06153415041403165404396a16586946394619460946540 box27758_10_gram72_run0_eq (box27758_10_gram72_run32_eq)

def box27758_10_gram72 : Tree 12 := .close 56 0x60a5a085a0655064605465a385baa398a98686a5a365a861a950a84065406593a0628091a061a341534150414031a4504396a495a1656053a062a061a351a9506540a165869463946094b584618485936593849390536053a06153415041403165404396a16586946394619460946540
private theorem box27758_10_gram72_checked : box27758_10_gram72.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram68_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram72_run (by decide +kernel)

def box27758_10_gram68 : Tree 12 := .split 11 0xa0626053609465938541534140318193439150919541 4 6 (-62208211221798) box27758_10_gram69 box27758_10_gram72
private theorem box27758_10_gram68_checked : box27758_10_gram68.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram60_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram68_run box27758_10_gram68_left_eq box27758_10_gram68_right_eq box27758_10_gram69_checked box27758_10_gram72_checked

def box27758_10_gram60 : Tree 12 := .split 0 0x0 1 9 (111338639490784) box27758_10_gram61 box27758_10_gram68
private theorem box27758_10_gram60_checked : box27758_10_gram60.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram59_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram60_run box27758_10_gram60_left_eq box27758_10_gram60_right_eq box27758_10_gram61_checked box27758_10_gram68_checked

private def box27758_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram59_right.bind (run row27758Orientation.signs 2 0x43968694))).map Grid.toRows)
private def box27758_10_gram73_run0 : Option (Grid 12) := box27758_10_gram73_run0Rows.map Grid.ofRows
private theorem box27758_10_gram73_run0_eq : (box27758_10_gram59_right.bind (run row27758Orientation.signs 2 0x43968694)) = box27758_10_gram73_run0 := by decide +kernel

private theorem box27758_10_gram73_run : box27758_10_gram59_right.bind (run row27758Orientation.signs 2 0x43968694) = box27758_10_gram73_run0 :=
  box27758_10_gram73_run0_eq

private def box27758_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram73_run0 0 0 1 9 (111338639490784) false).map Grid.toRows)
private def box27758_10_gram73_left : Option (Grid 12) := box27758_10_gram73_leftRows.map Grid.ofRows
private theorem box27758_10_gram73_left_eq : splitChild? row27758Orientation.signs box27758_10_gram73_run0 0 0 1 9 (111338639490784) false = box27758_10_gram73_left := by decide +kernel

private def box27758_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram73_run0 0 0 1 9 (111338639490784) true).map Grid.toRows)
private def box27758_10_gram73_right : Option (Grid 12) := box27758_10_gram73_rightRows.map Grid.ofRows
private theorem box27758_10_gram73_right_eq : splitChild? row27758Orientation.signs box27758_10_gram73_run0 0 0 1 9 (111338639490784) true = box27758_10_gram73_right := by decide +kernel

private def box27758_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram73_left.bind (run row27758Orientation.signs 32 0xa29692539053a950325095402130859352639053a0613250954052a6a16552639053a0623250654052a66053654052106094659353414031823021306198618482648193439180915091))).map Grid.toRows)
private def box27758_10_gram74_run0 : Option (Grid 12) := box27758_10_gram74_run0Rows.map Grid.ofRows
private theorem box27758_10_gram74_run0_eq : (box27758_10_gram73_left.bind (run row27758Orientation.signs 32 0xa29692539053a950325095402130859352639053a0613250954052a6a16552639053a0623250654052a66053654052106094659353414031823021306198618482648193439180915091)) = box27758_10_gram74_run0 := by decide +kernel

private def box27758_10_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram74_run0.bind (run row27758Orientation.signs 5 0xa29692539053a9503250))).map Grid.toRows)
private def box27758_10_gram74_run32 : Option (Grid 12) := box27758_10_gram74_run32Rows.map Grid.ofRows
private theorem box27758_10_gram74_run32_eq : (box27758_10_gram74_run0.bind (run row27758Orientation.signs 5 0xa29692539053a9503250)) = box27758_10_gram74_run32 := by decide +kernel

private theorem box27758_10_gram74_run : box27758_10_gram73_left.bind (run row27758Orientation.signs 37 0xa29692539053a950325095402130859352639053a0613250954052a6a16552639053a0623250654052a66053654052106094659353414031823021306198618482648193439180915091) = box27758_10_gram74_run32 :=
  run_from_eq row27758Orientation.signs 32 5 0xa29692539053a950325095402130859352639053a0613250954052a6a16552639053a0623250654052a66053654052106094659353414031823021306198618482648193439180915091 box27758_10_gram74_run0_eq (box27758_10_gram74_run32_eq)

private def box27758_10_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram74_run32 0 0 4 6 (-39801524007494) false).map Grid.toRows)
private def box27758_10_gram74_left : Option (Grid 12) := box27758_10_gram74_leftRows.map Grid.ofRows
private theorem box27758_10_gram74_left_eq : splitChild? row27758Orientation.signs box27758_10_gram74_run32 0 0 4 6 (-39801524007494) false = box27758_10_gram74_left := by decide +kernel

private def box27758_10_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram74_run32 0 0 4 6 (-39801524007494) true).map Grid.toRows)
private def box27758_10_gram74_right : Option (Grid 12) := box27758_10_gram74_rightRows.map Grid.ofRows
private theorem box27758_10_gram74_right_eq : splitChild? row27758Orientation.signs box27758_10_gram74_run32 0 0 4 6 (-39801524007494) true = box27758_10_gram74_right := by decide +kernel

private def box27758_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram74_left.bind (run row27758Orientation.signs 32 0x85a686a5a86465a3a382a451a821a3988296a98686a5a2639253a182a352a951a8212130a398a263a182a352a82132502130a3988296a26352639253a182a821a321a95032502130a398a296829652639253a381a061a821a950325052a6a1656593a062a06165408296a986a1658694639461946094a821))).map Grid.toRows)
private def box27758_10_gram75_run0 : Option (Grid 12) := box27758_10_gram75_run0Rows.map Grid.ofRows
private theorem box27758_10_gram75_run0_eq : (box27758_10_gram74_left.bind (run row27758Orientation.signs 32 0x85a686a5a86465a3a382a451a821a3988296a98686a5a2639253a182a352a951a8212130a398a263a182a352a82132502130a3988296a26352639253a182a821a321a95032502130a398a296829652639253a381a061a821a950325052a6a1656593a062a06165408296a986a1658694639461946094a821)) = box27758_10_gram75_run0 := by decide +kernel

private def box27758_10_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram75_run0.bind (run row27758Orientation.signs 28 0x85a686a5a86465a3a382a451a821a3988296a98686a5a2639253a182a352a951a8212130a398a263a182a352a82132502130a3988296a263))).map Grid.toRows)
private def box27758_10_gram75_run32 : Option (Grid 12) := box27758_10_gram75_run32Rows.map Grid.ofRows
private theorem box27758_10_gram75_run32_eq : (box27758_10_gram75_run0.bind (run row27758Orientation.signs 28 0x85a686a5a86465a3a382a451a821a3988296a98686a5a2639253a182a352a951a8212130a398a263a182a352a82132502130a3988296a263)) = box27758_10_gram75_run32 := by decide +kernel

private theorem box27758_10_gram75_run : box27758_10_gram74_left.bind (run row27758Orientation.signs 60 0x85a686a5a86465a3a382a451a821a3988296a98686a5a2639253a182a352a951a8212130a398a263a182a352a82132502130a3988296a26352639253a182a821a321a95032502130a398a296829652639253a381a061a821a950325052a6a1656593a062a06165408296a986a1658694639461946094a821) = box27758_10_gram75_run32 :=
  run_from_eq row27758Orientation.signs 32 28 0x85a686a5a86465a3a382a451a821a3988296a98686a5a2639253a182a352a951a8212130a398a263a182a352a82132502130a3988296a26352639253a182a821a321a95032502130a398a296829652639253a381a061a821a950325052a6a1656593a062a06165408296a986a1658694639461946094a821 box27758_10_gram75_run0_eq (box27758_10_gram75_run32_eq)

def box27758_10_gram75 : Tree 12 := .close 60 0x85a686a5a86465a3a382a451a821a3988296a98686a5a2639253a182a352a951a8212130a398a263a182a352a82132502130a3988296a26352639253a182a821a321a95032502130a398a296829652639253a381a061a821a950325052a6a1656593a062a06165408296a986a1658694639461946094a821
private theorem box27758_10_gram75_checked : box27758_10_gram75.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram74_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram75_run (by decide +kernel)

private def box27758_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram74_right.bind (run row27758Orientation.signs 7 0x91434351539885a6a89686946540))).map Grid.toRows)
private def box27758_10_gram76_run0 : Option (Grid 12) := box27758_10_gram76_run0Rows.map Grid.ofRows
private theorem box27758_10_gram76_run0_eq : (box27758_10_gram74_right.bind (run row27758Orientation.signs 7 0x91434351539885a6a89686946540)) = box27758_10_gram76_run0 := by decide +kernel

private theorem box27758_10_gram76_run : box27758_10_gram74_right.bind (run row27758Orientation.signs 7 0x91434351539885a6a89686946540) = box27758_10_gram76_run0 :=
  box27758_10_gram76_run0_eq

def box27758_10_gram76 : Tree 12 := .close 7 0x91434351539885a6a89686946540
private theorem box27758_10_gram76_checked : box27758_10_gram76.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram74_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram76_run (by decide +kernel)

def box27758_10_gram74 : Tree 12 := .split 37 0xa29692539053a950325095402130859352639053a0613250954052a6a16552639053a0623250654052a66053654052106094659353414031823021306198618482648193439180915091 4 6 (-39801524007494) box27758_10_gram75 box27758_10_gram76
private theorem box27758_10_gram74_checked : box27758_10_gram74.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram73_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram74_run box27758_10_gram74_left_eq box27758_10_gram74_right_eq box27758_10_gram75_checked box27758_10_gram76_checked

private def box27758_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram73_right.bind (run row27758Orientation.signs 19 0x98539540539885a6a89686948593659384939053654353415041403143966394439150919541))).map Grid.toRows)
private def box27758_10_gram77_run0 : Option (Grid 12) := box27758_10_gram77_run0Rows.map Grid.ofRows
private theorem box27758_10_gram77_run0_eq : (box27758_10_gram73_right.bind (run row27758Orientation.signs 19 0x98539540539885a6a89686948593659384939053654353415041403143966394439150919541)) = box27758_10_gram77_run0 := by decide +kernel

private theorem box27758_10_gram77_run : box27758_10_gram73_right.bind (run row27758Orientation.signs 19 0x98539540539885a6a89686948593659384939053654353415041403143966394439150919541) = box27758_10_gram77_run0 :=
  box27758_10_gram77_run0_eq

def box27758_10_gram77 : Tree 12 := .close 19 0x98539540539885a6a89686948593659384939053654353415041403143966394439150919541
private theorem box27758_10_gram77_checked : box27758_10_gram77.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram73_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram77_run (by decide +kernel)

def box27758_10_gram73 : Tree 12 := .split 2 0x43968694 1 9 (111338639490784) box27758_10_gram74 box27758_10_gram77
private theorem box27758_10_gram73_checked : box27758_10_gram73.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram59_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram73_run box27758_10_gram73_left_eq box27758_10_gram73_right_eq box27758_10_gram74_checked box27758_10_gram77_checked

def box27758_10_gram59 : Tree 12 := .split 1 0x6194 4 6 (-51004867614646) box27758_10_gram60 box27758_10_gram73
private theorem box27758_10_gram59_checked : box27758_10_gram59.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram49_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram59_run box27758_10_gram59_left_eq box27758_10_gram59_right_eq box27758_10_gram60_checked box27758_10_gram73_checked

def box27758_10_gram49 : Tree 12 := .split 0 0x0 1 9 (92036031765986) box27758_10_gram50 box27758_10_gram59
theorem box27758_10_gram49_checked : box27758_10_gram49.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram49_run box27758_10_gram49_left_eq box27758_10_gram49_right_eq box27758_10_gram50_checked box27758_10_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
