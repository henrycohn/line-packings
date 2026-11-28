module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box11.Bounds

/-! # Gram checks for row 27758 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_11_gram55_run : box27758_11_gram35_right.bind (run row27758Orientation.signs 0 0x0) = box27758_11_gram35_right :=
  run_from_zero row27758Orientation.signs 0 box27758_11_gram35_right

private def box27758_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram35_right 0 0 1 9 (92809665156422) false).map Grid.toRows)
private def box27758_11_gram55_left : Option (Grid 12) := box27758_11_gram55_leftRows.map Grid.ofRows
private theorem box27758_11_gram55_left_eq : splitChild? row27758Orientation.signs box27758_11_gram35_right 0 0 1 9 (92809665156422) false = box27758_11_gram55_left := by decide +kernel

private def box27758_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram35_right 0 0 1 9 (92809665156422) true).map Grid.toRows)
private def box27758_11_gram55_right : Option (Grid 12) := box27758_11_gram55_rightRows.map Grid.ofRows
private theorem box27758_11_gram55_right_eq : splitChild? row27758Orientation.signs box27758_11_gram35_right 0 0 1 9 (92809665156422) true = box27758_11_gram55_right := by decide +kernel

private def box27758_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram55_left.bind (run row27758Orientation.signs 15 0xa051a154a495915395405091534140314391915390535341954043915091))).map Grid.toRows)
private def box27758_11_gram56_run0 : Option (Grid 12) := box27758_11_gram56_run0Rows.map Grid.ofRows
private theorem box27758_11_gram56_run0_eq : (box27758_11_gram55_left.bind (run row27758Orientation.signs 15 0xa051a154a495915395405091534140314391915390535341954043915091)) = box27758_11_gram56_run0 := by decide +kernel

private theorem box27758_11_gram56_run : box27758_11_gram55_left.bind (run row27758Orientation.signs 15 0xa051a154a495915395405091534140314391915390535341954043915091) = box27758_11_gram56_run0 :=
  box27758_11_gram56_run0_eq

private def box27758_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram56_run0 0 0 4 6 (-51948717060131) false).map Grid.toRows)
private def box27758_11_gram56_left : Option (Grid 12) := box27758_11_gram56_leftRows.map Grid.ofRows
private theorem box27758_11_gram56_left_eq : splitChild? row27758Orientation.signs box27758_11_gram56_run0 0 0 4 6 (-51948717060131) false = box27758_11_gram56_left := by decide +kernel

private def box27758_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram56_run0 0 0 4 6 (-51948717060131) true).map Grid.toRows)
private def box27758_11_gram56_right : Option (Grid 12) := box27758_11_gram56_rightRows.map Grid.ofRows
private theorem box27758_11_gram56_right_eq : splitChild? row27758Orientation.signs box27758_11_gram56_run0 0 0 4 6 (-51948717060131) true = box27758_11_gram56_right := by decide +kernel

private def box27758_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram56_left.bind (run row27758Orientation.signs 20 0xa950a051a896a154a950a450a051a154a450a051a154a450a051a154a450a495a950a06286946094))).map Grid.toRows)
private def box27758_11_gram57_run0 : Option (Grid 12) := box27758_11_gram57_run0Rows.map Grid.ofRows
private theorem box27758_11_gram57_run0_eq : (box27758_11_gram56_left.bind (run row27758Orientation.signs 20 0xa950a051a896a154a950a450a051a154a450a051a154a450a051a154a450a495a950a06286946094)) = box27758_11_gram57_run0 := by decide +kernel

private theorem box27758_11_gram57_run : box27758_11_gram56_left.bind (run row27758Orientation.signs 20 0xa950a051a896a154a950a450a051a154a450a051a154a450a051a154a450a495a950a06286946094) = box27758_11_gram57_run0 :=
  box27758_11_gram57_run0_eq

private def box27758_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram57_run0 0 0 1 9 (75620983467096) false).map Grid.toRows)
private def box27758_11_gram57_left : Option (Grid 12) := box27758_11_gram57_leftRows.map Grid.ofRows
private theorem box27758_11_gram57_left_eq : splitChild? row27758Orientation.signs box27758_11_gram57_run0 0 0 1 9 (75620983467096) false = box27758_11_gram57_left := by decide +kernel

private def box27758_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram57_run0 0 0 1 9 (75620983467096) true).map Grid.toRows)
private def box27758_11_gram57_right : Option (Grid 12) := box27758_11_gram57_rightRows.map Grid.ofRows
private theorem box27758_11_gram57_right_eq : splitChild? row27758Orientation.signs box27758_11_gram57_run0 0 0 1 9 (75620983467096) true = box27758_11_gram57_right := by decide +kernel

private def box27758_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram57_left.bind (run row27758Orientation.signs 11 0x40a5a085a08485938493809385914391809150914091))).map Grid.toRows)
private def box27758_11_gram58_run0 : Option (Grid 12) := box27758_11_gram58_run0Rows.map Grid.ofRows
private theorem box27758_11_gram58_run0_eq : (box27758_11_gram57_left.bind (run row27758Orientation.signs 11 0x40a5a085a08485938493809385914391809150914091)) = box27758_11_gram58_run0 := by decide +kernel

private theorem box27758_11_gram58_run : box27758_11_gram57_left.bind (run row27758Orientation.signs 11 0x40a5a085a08485938493809385914391809150914091) = box27758_11_gram58_run0 :=
  box27758_11_gram58_run0_eq

def box27758_11_gram58 : Tree 12 := .close 11 0x40a5a085a08485938493809385914391809150914091
private theorem box27758_11_gram58_checked : box27758_11_gram58.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram58_run (by decide +kernel)

private def box27758_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram57_right.bind (run row27758Orientation.signs 20 0x918484a1a481a184a154a45040a5a085a084859184918091a0518541a450a8968694819384915091))).map Grid.toRows)
private def box27758_11_gram59_run0 : Option (Grid 12) := box27758_11_gram59_run0Rows.map Grid.ofRows
private theorem box27758_11_gram59_run0_eq : (box27758_11_gram57_right.bind (run row27758Orientation.signs 20 0x918484a1a481a184a154a45040a5a085a084859184918091a0518541a450a8968694819384915091)) = box27758_11_gram59_run0 := by decide +kernel

private theorem box27758_11_gram59_run : box27758_11_gram57_right.bind (run row27758Orientation.signs 20 0x918484a1a481a184a154a45040a5a085a084859184918091a0518541a450a8968694819384915091) = box27758_11_gram59_run0 :=
  box27758_11_gram59_run0_eq

def box27758_11_gram59 : Tree 12 := .close 20 0x918484a1a481a184a154a45040a5a085a084859184918091a0518541a450a8968694819384915091
private theorem box27758_11_gram59_checked : box27758_11_gram59.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram59_run (by decide +kernel)

def box27758_11_gram57 : Tree 12 := .split 20 0xa950a051a896a154a950a450a051a154a450a051a154a450a051a154a450a495a950a06286946094 1 9 (75620983467096) box27758_11_gram58 box27758_11_gram59
private theorem box27758_11_gram57_checked : box27758_11_gram57.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram57_run box27758_11_gram57_left_eq box27758_11_gram57_right_eq box27758_11_gram58_checked box27758_11_gram59_checked

private def box27758_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram56_right.bind (run row27758Orientation.signs 12 0x925332505210213032505210213032505210213052a66594))).map Grid.toRows)
private def box27758_11_gram60_run0 : Option (Grid 12) := box27758_11_gram60_run0Rows.map Grid.ofRows
private theorem box27758_11_gram60_run0_eq : (box27758_11_gram56_right.bind (run row27758Orientation.signs 12 0x925332505210213032505210213032505210213052a66594)) = box27758_11_gram60_run0 := by decide +kernel

private theorem box27758_11_gram60_run : box27758_11_gram56_right.bind (run row27758Orientation.signs 12 0x925332505210213032505210213032505210213052a66594) = box27758_11_gram60_run0 :=
  box27758_11_gram60_run0_eq

private def box27758_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram60_run0 0 0 1 9 (75620983467096) false).map Grid.toRows)
private def box27758_11_gram60_left : Option (Grid 12) := box27758_11_gram60_leftRows.map Grid.ofRows
private theorem box27758_11_gram60_left_eq : splitChild? row27758Orientation.signs box27758_11_gram60_run0 0 0 1 9 (75620983467096) false = box27758_11_gram60_left := by decide +kernel

private def box27758_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram60_run0 0 0 1 9 (75620983467096) true).map Grid.toRows)
private def box27758_11_gram60_right : Option (Grid 12) := box27758_11_gram60_rightRows.map Grid.ofRows
private theorem box27758_11_gram60_right_eq : splitChild? row27758Orientation.signs box27758_11_gram60_run0 0 0 1 9 (75620983467096) true = box27758_11_gram60_right := by decide +kernel

private def box27758_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram60_left.bind (run row27758Orientation.signs 32 0x40a5a08585938053a852a052509152815341825095408230213085baa896a2968694b584859384938093527391539053759143918091509153414031a9509250325095407320521052a665947394819470949784849391539053a05253914391529150914091974195312130))).map Grid.toRows)
private def box27758_11_gram61_run0 : Option (Grid 12) := box27758_11_gram61_run0Rows.map Grid.ofRows
private theorem box27758_11_gram61_run0_eq : (box27758_11_gram60_left.bind (run row27758Orientation.signs 32 0x40a5a08585938053a852a052509152815341825095408230213085baa896a2968694b584859384938093527391539053759143918091509153414031a9509250325095407320521052a665947394819470949784849391539053a05253914391529150914091974195312130)) = box27758_11_gram61_run0 := by decide +kernel

private def box27758_11_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram61_run0.bind (run row27758Orientation.signs 22 0x40a5a08585938053a852a052509152815341825095408230213085baa896a2968694b5848593849380935273))).map Grid.toRows)
private def box27758_11_gram61_run32 : Option (Grid 12) := box27758_11_gram61_run32Rows.map Grid.ofRows
private theorem box27758_11_gram61_run32_eq : (box27758_11_gram61_run0.bind (run row27758Orientation.signs 22 0x40a5a08585938053a852a052509152815341825095408230213085baa896a2968694b5848593849380935273)) = box27758_11_gram61_run32 := by decide +kernel

private theorem box27758_11_gram61_run : box27758_11_gram60_left.bind (run row27758Orientation.signs 54 0x40a5a08585938053a852a052509152815341825095408230213085baa896a2968694b584859384938093527391539053759143918091509153414031a9509250325095407320521052a665947394819470949784849391539053a05253914391529150914091974195312130) = box27758_11_gram61_run32 :=
  run_from_eq row27758Orientation.signs 32 22 0x40a5a08585938053a852a052509152815341825095408230213085baa896a2968694b584859384938093527391539053759143918091509153414031a9509250325095407320521052a665947394819470949784849391539053a05253914391529150914091974195312130 box27758_11_gram61_run0_eq (box27758_11_gram61_run32_eq)

def box27758_11_gram61 : Tree 12 := .close 54 0x40a5a08585938053a852a052509152815341825095408230213085baa896a2968694b584859384938093527391539053759143918091509153414031a9509250325095407320521052a665947394819470949784849391539053a05253914391529150914091974195312130
private theorem box27758_11_gram61_checked : box27758_11_gram61.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram60_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram61_run (by decide +kernel)

private def box27758_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram60_right.bind (run row27758Orientation.signs 32 0xa2968296a4957364a15452732173a0527632a9509250325021305210a296a49573645273a0527632a9509250325021305210a2965273a052a950925032502130521073645273a0527632a051325021305210a154527332502130a4957364527376323250521052732130732073647054659360939053763275918491809197818541534140313250954082307320521086947364705481937591849143918091509197412130))).map Grid.toRows)
private def box27758_11_gram62_run0 : Option (Grid 12) := box27758_11_gram62_run0Rows.map Grid.ofRows
private theorem box27758_11_gram62_run0_eq : (box27758_11_gram60_right.bind (run row27758Orientation.signs 32 0xa2968296a4957364a15452732173a0527632a9509250325021305210a296a49573645273a0527632a9509250325021305210a2965273a052a950925032502130521073645273a0527632a051325021305210a154527332502130a4957364527376323250521052732130732073647054659360939053763275918491809197818541534140313250954082307320521086947364705481937591849143918091509197412130)) = box27758_11_gram62_run0 := by decide +kernel

private def box27758_11_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram62_run0.bind (run row27758Orientation.signs 32 0xa2968296a4957364a15452732173a0527632a9509250325021305210a296a49573645273a0527632a9509250325021305210a2965273a052a950925032502130521073645273a0527632a051325021305210a154527332502130a49573645273763232505210))).map Grid.toRows)
private def box27758_11_gram62_run32 : Option (Grid 12) := box27758_11_gram62_run32Rows.map Grid.ofRows
private theorem box27758_11_gram62_run32_eq : (box27758_11_gram62_run0.bind (run row27758Orientation.signs 32 0xa2968296a4957364a15452732173a0527632a9509250325021305210a296a49573645273a0527632a9509250325021305210a2965273a052a950925032502130521073645273a0527632a051325021305210a154527332502130a49573645273763232505210)) = box27758_11_gram62_run32 := by decide +kernel

private def box27758_11_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram62_run32.bind (run row27758Orientation.signs 19 0xa2968296a4957364a15452732173a0527632a9509250325021305210a296a49573645273a052))).map Grid.toRows)
private def box27758_11_gram62_run64 : Option (Grid 12) := box27758_11_gram62_run64Rows.map Grid.ofRows
private theorem box27758_11_gram62_run64_eq : (box27758_11_gram62_run32.bind (run row27758Orientation.signs 19 0xa2968296a4957364a15452732173a0527632a9509250325021305210a296a49573645273a052)) = box27758_11_gram62_run64 := by decide +kernel

private theorem box27758_11_gram62_run : box27758_11_gram60_right.bind (run row27758Orientation.signs 83 0xa2968296a4957364a15452732173a0527632a9509250325021305210a296a49573645273a0527632a9509250325021305210a2965273a052a950925032502130521073645273a0527632a051325021305210a154527332502130a4957364527376323250521052732130732073647054659360939053763275918491809197818541534140313250954082307320521086947364705481937591849143918091509197412130) = box27758_11_gram62_run64 :=
  run_from_eq row27758Orientation.signs 32 51 0xa2968296a4957364a15452732173a0527632a9509250325021305210a296a49573645273a0527632a9509250325021305210a2965273a052a950925032502130521073645273a0527632a051325021305210a154527332502130a4957364527376323250521052732130732073647054659360939053763275918491809197818541534140313250954082307320521086947364705481937591849143918091509197412130 box27758_11_gram62_run0_eq (run_from_eq row27758Orientation.signs 32 19 0xa2968296a4957364a15452732173a0527632a9509250325021305210a296a49573645273a0527632a9509250325021305210a2965273a052a950925032502130521073645273a0527632a051325021305210a154527332502130a49573645273763232505210 box27758_11_gram62_run32_eq (box27758_11_gram62_run64_eq))

private def box27758_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram62_run64 0 0 4 6 (-40786402991447) false).map Grid.toRows)
private def box27758_11_gram62_left : Option (Grid 12) := box27758_11_gram62_leftRows.map Grid.ofRows
private theorem box27758_11_gram62_left_eq : splitChild? row27758Orientation.signs box27758_11_gram62_run64 0 0 4 6 (-40786402991447) false = box27758_11_gram62_left := by decide +kernel

private def box27758_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram62_run64 0 0 4 6 (-40786402991447) true).map Grid.toRows)
private def box27758_11_gram62_right : Option (Grid 12) := box27758_11_gram62_rightRows.map Grid.ofRows
private theorem box27758_11_gram62_right_eq : splitChild? row27758Orientation.signs box27758_11_gram62_run64 0 0 4 6 (-40786402991447) true = box27758_11_gram62_right := by decide +kernel

private def box27758_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram62_left.bind (run row27758Orientation.signs 32 0x86a4a864a450a098a896a986a064a051a950a450a182a052a0512130a896a296829652732173a182a95092503250213073205210a2968296736470545273217376327591a051a950925032502130732052109764a15470545273a06276327591a051325021305210a4958694609497647364a15452737632a950325021305210))).map Grid.toRows)
private def box27758_11_gram63_run0 : Option (Grid 12) := box27758_11_gram63_run0Rows.map Grid.ofRows
private theorem box27758_11_gram63_run0_eq : (box27758_11_gram62_left.bind (run row27758Orientation.signs 32 0x86a4a864a450a098a896a986a064a051a950a450a182a052a0512130a896a296829652732173a182a95092503250213073205210a2968296736470545273217376327591a051a950925032502130732052109764a15470545273a06276327591a051325021305210a4958694609497647364a15452737632a950325021305210)) = box27758_11_gram63_run0 := by decide +kernel

private def box27758_11_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram63_run0.bind (run row27758Orientation.signs 32 0x86a4a864a450a098a896a986a064a051a950a450a182a052a0512130a896a296829652732173a182a95092503250213073205210a29682967364705452732173))).map Grid.toRows)
private def box27758_11_gram63_run32 : Option (Grid 12) := box27758_11_gram63_run32Rows.map Grid.ofRows
private theorem box27758_11_gram63_run32_eq : (box27758_11_gram63_run0.bind (run row27758Orientation.signs 32 0x86a4a864a450a098a896a986a064a051a950a450a182a052a0512130a896a296829652732173a182a95092503250213073205210a29682967364705452732173)) = box27758_11_gram63_run32 := by decide +kernel

private theorem box27758_11_gram63_run : box27758_11_gram62_left.bind (run row27758Orientation.signs 64 0x86a4a864a450a098a896a986a064a051a950a450a182a052a0512130a896a296829652732173a182a95092503250213073205210a2968296736470545273217376327591a051a950925032502130732052109764a15470545273a06276327591a051325021305210a4958694609497647364a15452737632a950325021305210) = box27758_11_gram63_run32 :=
  run_from_eq row27758Orientation.signs 32 32 0x86a4a864a450a098a896a986a064a051a950a450a182a052a0512130a896a296829652732173a182a95092503250213073205210a2968296736470545273217376327591a051a950925032502130732052109764a15470545273a06276327591a051325021305210a4958694609497647364a15452737632a950325021305210 box27758_11_gram63_run0_eq (box27758_11_gram63_run32_eq)

def box27758_11_gram63 : Tree 12 := .close 64 0x86a4a864a450a098a896a986a064a051a950a450a182a052a0512130a896a296829652732173a182a95092503250213073205210a2968296736470545273217376327591a051a950925032502130732052109764a15470545273a06276327591a051325021305210a4958694609497647364a15452737632a950325021305210
private theorem box27758_11_gram63_checked : box27758_11_gram63.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram62_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram63_run (by decide +kernel)

private def box27758_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram62_right.bind (run row27758Orientation.signs 32 0xa263a253a382a852a352528182513250213085a652a6a396a296a986a28565935281a9509250325065402130639885a652a6a8968296a395869465946094926442639253a0524281a051325021305210))).map Grid.toRows)
private def box27758_11_gram64_run0 : Option (Grid 12) := box27758_11_gram64_run0Rows.map Grid.ofRows
private theorem box27758_11_gram64_run0_eq : (box27758_11_gram62_right.bind (run row27758Orientation.signs 32 0xa263a253a382a852a352528182513250213085a652a6a396a296a986a28565935281a9509250325065402130639885a652a6a8968296a395869465946094926442639253a0524281a051325021305210)) = box27758_11_gram64_run0 := by decide +kernel

private def box27758_11_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram64_run0.bind (run row27758Orientation.signs 8 0xa263a253a382a852a352528182513250))).map Grid.toRows)
private def box27758_11_gram64_run32 : Option (Grid 12) := box27758_11_gram64_run32Rows.map Grid.ofRows
private theorem box27758_11_gram64_run32_eq : (box27758_11_gram64_run0.bind (run row27758Orientation.signs 8 0xa263a253a382a852a352528182513250)) = box27758_11_gram64_run32 := by decide +kernel

private theorem box27758_11_gram64_run : box27758_11_gram62_right.bind (run row27758Orientation.signs 40 0xa263a253a382a852a352528182513250213085a652a6a396a296a986a28565935281a9509250325065402130639885a652a6a8968296a395869465946094926442639253a0524281a051325021305210) = box27758_11_gram64_run32 :=
  run_from_eq row27758Orientation.signs 32 8 0xa263a253a382a852a352528182513250213085a652a6a396a296a986a28565935281a9509250325065402130639885a652a6a8968296a395869465946094926442639253a0524281a051325021305210 box27758_11_gram64_run0_eq (box27758_11_gram64_run32_eq)

def box27758_11_gram64 : Tree 12 := .close 40 0xa263a253a382a852a352528182513250213085a652a6a396a296a986a28565935281a9509250325065402130639885a652a6a8968296a395869465946094926442639253a0524281a051325021305210
private theorem box27758_11_gram64_checked : box27758_11_gram64.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram64_run (by decide +kernel)

def box27758_11_gram62 : Tree 12 := .split 83 0xa2968296a4957364a15452732173a0527632a9509250325021305210a296a49573645273a0527632a9509250325021305210a2965273a052a950925032502130521073645273a0527632a051325021305210a154527332502130a4957364527376323250521052732130732073647054659360939053763275918491809197818541534140313250954082307320521086947364705481937591849143918091509197412130 4 6 (-40786402991447) box27758_11_gram63 box27758_11_gram64
private theorem box27758_11_gram62_checked : box27758_11_gram62.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram60_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram62_run box27758_11_gram62_left_eq box27758_11_gram62_right_eq box27758_11_gram63_checked box27758_11_gram64_checked

def box27758_11_gram60 : Tree 12 := .split 12 0x925332505210213032505210213032505210213052a66594 1 9 (75620983467096) box27758_11_gram61 box27758_11_gram62
private theorem box27758_11_gram60_checked : box27758_11_gram60.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram56_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram60_run box27758_11_gram60_left_eq box27758_11_gram60_right_eq box27758_11_gram61_checked box27758_11_gram62_checked

def box27758_11_gram56 : Tree 12 := .split 15 0xa051a154a495915395405091534140314391915390535341954043915091 4 6 (-51948717060131) box27758_11_gram57 box27758_11_gram60
private theorem box27758_11_gram56_checked : box27758_11_gram56.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram55_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram56_run box27758_11_gram56_left_eq box27758_11_gram56_right_eq box27758_11_gram57_checked box27758_11_gram60_checked

private def box27758_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram55_right.bind (run row27758Orientation.signs 1 0x6194))).map Grid.toRows)
private def box27758_11_gram65_run0 : Option (Grid 12) := box27758_11_gram65_run0Rows.map Grid.ofRows
private theorem box27758_11_gram65_run0_eq : (box27758_11_gram55_right.bind (run row27758Orientation.signs 1 0x6194)) = box27758_11_gram65_run0 := by decide +kernel

private theorem box27758_11_gram65_run : box27758_11_gram55_right.bind (run row27758Orientation.signs 1 0x6194) = box27758_11_gram65_run0 :=
  box27758_11_gram65_run0_eq

private def box27758_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram65_run0 0 0 4 6 (-51948717060131) false).map Grid.toRows)
private def box27758_11_gram65_left : Option (Grid 12) := box27758_11_gram65_leftRows.map Grid.ofRows
private theorem box27758_11_gram65_left_eq : splitChild? row27758Orientation.signs box27758_11_gram65_run0 0 0 4 6 (-51948717060131) false = box27758_11_gram65_left := by decide +kernel

private def box27758_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram65_run0 0 0 4 6 (-51948717060131) true).map Grid.toRows)
private def box27758_11_gram65_right : Option (Grid 12) := box27758_11_gram65_rightRows.map Grid.ofRows
private theorem box27758_11_gram65_right_eq : splitChild? row27758Orientation.signs box27758_11_gram65_run0 0 0 4 6 (-51948717060131) true = box27758_11_gram65_right := by decide +kernel

private theorem box27758_11_gram66_run : box27758_11_gram65_left.bind (run row27758Orientation.signs 0 0x0) = box27758_11_gram65_left :=
  run_from_zero row27758Orientation.signs 0 box27758_11_gram65_left

private def box27758_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram65_left 0 0 1 9 (112044906633969) false).map Grid.toRows)
private def box27758_11_gram66_left : Option (Grid 12) := box27758_11_gram66_leftRows.map Grid.ofRows
private theorem box27758_11_gram66_left_eq : splitChild? row27758Orientation.signs box27758_11_gram65_left 0 0 1 9 (112044906633969) false = box27758_11_gram66_left := by decide +kernel

private def box27758_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram65_left 0 0 1 9 (112044906633969) true).map Grid.toRows)
private def box27758_11_gram66_right : Option (Grid 12) := box27758_11_gram66_rightRows.map Grid.ofRows
private theorem box27758_11_gram66_right_eq : splitChild? row27758Orientation.signs box27758_11_gram65_left 0 0 1 9 (112044906633969) true = box27758_11_gram66_right := by decide +kernel

private def box27758_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram66_left.bind (run row27758Orientation.signs 9 0xa154a4959540905353414031439150919541))).map Grid.toRows)
private def box27758_11_gram67_run0 : Option (Grid 12) := box27758_11_gram67_run0Rows.map Grid.ofRows
private theorem box27758_11_gram67_run0_eq : (box27758_11_gram66_left.bind (run row27758Orientation.signs 9 0xa154a4959540905353414031439150919541)) = box27758_11_gram67_run0 := by decide +kernel

private theorem box27758_11_gram67_run : box27758_11_gram66_left.bind (run row27758Orientation.signs 9 0xa154a4959540905353414031439150919541) = box27758_11_gram67_run0 :=
  box27758_11_gram67_run0_eq

private def box27758_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram67_run0 0 0 4 6 (-63111031128815) false).map Grid.toRows)
private def box27758_11_gram67_left : Option (Grid 12) := box27758_11_gram67_leftRows.map Grid.ofRows
private theorem box27758_11_gram67_left_eq : splitChild? row27758Orientation.signs box27758_11_gram67_run0 0 0 4 6 (-63111031128815) false = box27758_11_gram67_left := by decide +kernel

private def box27758_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram67_run0 0 0 4 6 (-63111031128815) true).map Grid.toRows)
private def box27758_11_gram67_right : Option (Grid 12) := box27758_11_gram67_rightRows.map Grid.ofRows
private theorem box27758_11_gram67_right_eq : splitChild? row27758Orientation.signs box27758_11_gram67_run0 0 0 4 6 (-63111031128815) true = box27758_11_gram67_right := by decide +kernel

private def box27758_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram67_left.bind (run row27758Orientation.signs 5 0x97647620709460949764))).map Grid.toRows)
private def box27758_11_gram68_run0 : Option (Grid 12) := box27758_11_gram68_run0Rows.map Grid.ofRows
private theorem box27758_11_gram68_run0_eq : (box27758_11_gram67_left.bind (run row27758Orientation.signs 5 0x97647620709460949764)) = box27758_11_gram68_run0 := by decide +kernel

private theorem box27758_11_gram68_run : box27758_11_gram67_left.bind (run row27758Orientation.signs 5 0x97647620709460949764) = box27758_11_gram68_run0 :=
  box27758_11_gram68_run0_eq

private def box27758_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram68_run0 0 0 1 9 (102427285895195) false).map Grid.toRows)
private def box27758_11_gram68_left : Option (Grid 12) := box27758_11_gram68_leftRows.map Grid.ofRows
private theorem box27758_11_gram68_left_eq : splitChild? row27758Orientation.signs box27758_11_gram68_run0 0 0 1 9 (102427285895195) false = box27758_11_gram68_left := by decide +kernel

private def box27758_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram68_run0 0 0 1 9 (102427285895195) true).map Grid.toRows)
private def box27758_11_gram68_right : Option (Grid 12) := box27758_11_gram68_rightRows.map Grid.ofRows
private theorem box27758_11_gram68_right_eq : splitChild? row27758Orientation.signs box27758_11_gram68_run0 0 0 1 9 (102427285895195) true = box27758_11_gram68_right := by decide +kernel

private def box27758_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram68_left.bind (run row27758Orientation.signs 29 0x40a5a085a084a450a896a0618541a950954086946094a164a1549053a06284918091a05153414031a49561946094819343915091409195419031))).map Grid.toRows)
private def box27758_11_gram69_run0 : Option (Grid 12) := box27758_11_gram69_run0Rows.map Grid.ofRows
private theorem box27758_11_gram69_run0_eq : (box27758_11_gram68_left.bind (run row27758Orientation.signs 29 0x40a5a085a084a450a896a0618541a950954086946094a164a1549053a06284918091a05153414031a49561946094819343915091409195419031)) = box27758_11_gram69_run0 := by decide +kernel

private theorem box27758_11_gram69_run : box27758_11_gram68_left.bind (run row27758Orientation.signs 29 0x40a5a085a084a450a896a0618541a950954086946094a164a1549053a06284918091a05153414031a49561946094819343915091409195419031) = box27758_11_gram69_run0 :=
  box27758_11_gram69_run0_eq

def box27758_11_gram69 : Tree 12 := .close 29 0x40a5a085a084a450a896a0618541a950954086946094a164a1549053a06284918091a05153414031a49561946094819343915091409195419031
private theorem box27758_11_gram69_checked : box27758_11_gram69.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram68_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram69_run (by decide +kernel)

private def box27758_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram68_right.bind (run row27758Orientation.signs 32 0x60a5a085a06565748593a061a841a45065407620a16570946094976470549053a062759180915091a061954065407620709460949764a1647054905375915091534140317620619470948193905353914391509197419541))).map Grid.toRows)
private def box27758_11_gram70_run0 : Option (Grid 12) := box27758_11_gram70_run0Rows.map Grid.ofRows
private theorem box27758_11_gram70_run0_eq : (box27758_11_gram68_right.bind (run row27758Orientation.signs 32 0x60a5a085a06565748593a061a841a45065407620a16570946094976470549053a062759180915091a061954065407620709460949764a1647054905375915091534140317620619470948193905353914391509197419541)) = box27758_11_gram70_run0 := by decide +kernel

private def box27758_11_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram70_run0.bind (run row27758Orientation.signs 12 0x60a5a085a06565748593a061a841a45065407620a1657094))).map Grid.toRows)
private def box27758_11_gram70_run32 : Option (Grid 12) := box27758_11_gram70_run32Rows.map Grid.ofRows
private theorem box27758_11_gram70_run32_eq : (box27758_11_gram70_run0.bind (run row27758Orientation.signs 12 0x60a5a085a06565748593a061a841a45065407620a1657094)) = box27758_11_gram70_run32 := by decide +kernel

private theorem box27758_11_gram70_run : box27758_11_gram68_right.bind (run row27758Orientation.signs 44 0x60a5a085a06565748593a061a841a45065407620a16570946094976470549053a062759180915091a061954065407620709460949764a1647054905375915091534140317620619470948193905353914391509197419541) = box27758_11_gram70_run32 :=
  run_from_eq row27758Orientation.signs 32 12 0x60a5a085a06565748593a061a841a45065407620a16570946094976470549053a062759180915091a061954065407620709460949764a1647054905375915091534140317620619470948193905353914391509197419541 box27758_11_gram70_run0_eq (box27758_11_gram70_run32_eq)

def box27758_11_gram70 : Tree 12 := .close 44 0x60a5a085a06565748593a061a841a45065407620a16570946094976470549053a062759180915091a061954065407620709460949764a1647054905375915091534140317620619470948193905353914391509197419541
private theorem box27758_11_gram70_checked : box27758_11_gram70.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram68_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram70_run (by decide +kernel)

def box27758_11_gram68 : Tree 12 := .split 5 0x97647620709460949764 1 9 (102427285895195) box27758_11_gram69 box27758_11_gram70
private theorem box27758_11_gram68_checked : box27758_11_gram68.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram67_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram68_run box27758_11_gram68_left_eq box27758_11_gram68_right_eq box27758_11_gram69_checked box27758_11_gram70_checked

private theorem box27758_11_gram71_run : box27758_11_gram67_right.bind (run row27758Orientation.signs 0 0x0) = box27758_11_gram67_right :=
  run_from_zero row27758Orientation.signs 0 box27758_11_gram67_right

private def box27758_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram67_right 0 0 1 9 (102427285895195) false).map Grid.toRows)
private def box27758_11_gram71_left : Option (Grid 12) := box27758_11_gram71_leftRows.map Grid.ofRows
private theorem box27758_11_gram71_left_eq : splitChild? row27758Orientation.signs box27758_11_gram67_right 0 0 1 9 (102427285895195) false = box27758_11_gram71_left := by decide +kernel

private def box27758_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram67_right 0 0 1 9 (102427285895195) true).map Grid.toRows)
private def box27758_11_gram71_right : Option (Grid 12) := box27758_11_gram71_rightRows.map Grid.ofRows
private theorem box27758_11_gram71_right_eq : splitChild? row27758Orientation.signs box27758_11_gram67_right 0 0 1 9 (102427285895195) true = box27758_11_gram71_right := by decide +kernel

private def box27758_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram71_left.bind (run row27758Orientation.signs 32 0xa084a06480538451a45085baa098a896b584a0648593a061a950a4509540a165869460949053a062849180915091a061534140316540619460948193905353914391509140919541))).map Grid.toRows)
private def box27758_11_gram72_run0 : Option (Grid 12) := box27758_11_gram72_run0Rows.map Grid.ofRows
private theorem box27758_11_gram72_run0_eq : (box27758_11_gram71_left.bind (run row27758Orientation.signs 32 0xa084a06480538451a45085baa098a896b584a0648593a061a950a4509540a165869460949053a062849180915091a061534140316540619460948193905353914391509140919541)) = box27758_11_gram72_run0 := by decide +kernel

private def box27758_11_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram72_run0.bind (run row27758Orientation.signs 4 0xa084a06480538451))).map Grid.toRows)
private def box27758_11_gram72_run32 : Option (Grid 12) := box27758_11_gram72_run32Rows.map Grid.ofRows
private theorem box27758_11_gram72_run32_eq : (box27758_11_gram72_run0.bind (run row27758Orientation.signs 4 0xa084a06480538451)) = box27758_11_gram72_run32 := by decide +kernel

private theorem box27758_11_gram72_run : box27758_11_gram71_left.bind (run row27758Orientation.signs 36 0xa084a06480538451a45085baa098a896b584a0648593a061a950a4509540a165869460949053a062849180915091a061534140316540619460948193905353914391509140919541) = box27758_11_gram72_run32 :=
  run_from_eq row27758Orientation.signs 32 4 0xa084a06480538451a45085baa098a896b584a0648593a061a950a4509540a165869460949053a062849180915091a061534140316540619460948193905353914391509140919541 box27758_11_gram72_run0_eq (box27758_11_gram72_run32_eq)

def box27758_11_gram72 : Tree 12 := .close 36 0xa084a06480538451a45085baa098a896b584a0648593a061a950a4509540a165869460949053a062849180915091a061534140316540619460948193905353914391509140919541
private theorem box27758_11_gram72_checked : box27758_11_gram72.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram71_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram72_run (by decide +kernel)

private def box27758_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram71_right.bind (run row27758Orientation.signs 32 0xa980a950a850a098a986a06560948593905380915091a061a841a950a45095406540a1658694609465939053a0628491a06153414031654063946194609481934391509140919541))).map Grid.toRows)
private def box27758_11_gram73_run0 : Option (Grid 12) := box27758_11_gram73_run0Rows.map Grid.ofRows
private theorem box27758_11_gram73_run0_eq : (box27758_11_gram71_right.bind (run row27758Orientation.signs 32 0xa980a950a850a098a986a06560948593905380915091a061a841a950a45095406540a1658694609465939053a0628491a06153414031654063946194609481934391509140919541)) = box27758_11_gram73_run0 := by decide +kernel

private def box27758_11_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram73_run0.bind (run row27758Orientation.signs 4 0xa980a950a850a098))).map Grid.toRows)
private def box27758_11_gram73_run32 : Option (Grid 12) := box27758_11_gram73_run32Rows.map Grid.ofRows
private theorem box27758_11_gram73_run32_eq : (box27758_11_gram73_run0.bind (run row27758Orientation.signs 4 0xa980a950a850a098)) = box27758_11_gram73_run32 := by decide +kernel

private theorem box27758_11_gram73_run : box27758_11_gram71_right.bind (run row27758Orientation.signs 36 0xa980a950a850a098a986a06560948593905380915091a061a841a950a45095406540a1658694609465939053a0628491a06153414031654063946194609481934391509140919541) = box27758_11_gram73_run32 :=
  run_from_eq row27758Orientation.signs 32 4 0xa980a950a850a098a986a06560948593905380915091a061a841a950a45095406540a1658694609465939053a0628491a06153414031654063946194609481934391509140919541 box27758_11_gram73_run0_eq (box27758_11_gram73_run32_eq)

def box27758_11_gram73 : Tree 12 := .close 36 0xa980a950a850a098a986a06560948593905380915091a061a841a950a45095406540a1658694609465939053a0628491a06153414031654063946194609481934391509140919541
private theorem box27758_11_gram73_checked : box27758_11_gram73.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram71_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram73_run (by decide +kernel)

def box27758_11_gram71 : Tree 12 := .split 0 0x0 1 9 (102427285895195) box27758_11_gram72 box27758_11_gram73
private theorem box27758_11_gram71_checked : box27758_11_gram71.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram67_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram71_run box27758_11_gram71_left_eq box27758_11_gram71_right_eq box27758_11_gram72_checked box27758_11_gram73_checked

def box27758_11_gram67 : Tree 12 := .split 9 0xa154a4959540905353414031439150919541 4 6 (-63111031128815) box27758_11_gram68 box27758_11_gram71
private theorem box27758_11_gram67_checked : box27758_11_gram67.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram66_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram67_run box27758_11_gram67_left_eq box27758_11_gram67_right_eq box27758_11_gram68_checked box27758_11_gram71_checked

private def box27758_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram66_right.bind (run row27758Orientation.signs 6 0x403181934391509195419031))).map Grid.toRows)
private def box27758_11_gram74_run0 : Option (Grid 12) := box27758_11_gram74_run0Rows.map Grid.ofRows
private theorem box27758_11_gram74_run0_eq : (box27758_11_gram66_right.bind (run row27758Orientation.signs 6 0x403181934391509195419031)) = box27758_11_gram74_run0 := by decide +kernel

private theorem box27758_11_gram74_run : box27758_11_gram66_right.bind (run row27758Orientation.signs 6 0x403181934391509195419031) = box27758_11_gram74_run0 :=
  box27758_11_gram74_run0_eq

private def box27758_11_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram74_run0 0 0 4 6 (-63111031128815) false).map Grid.toRows)
private def box27758_11_gram74_left : Option (Grid 12) := box27758_11_gram74_leftRows.map Grid.ofRows
private theorem box27758_11_gram74_left_eq : splitChild? row27758Orientation.signs box27758_11_gram74_run0 0 0 4 6 (-63111031128815) false = box27758_11_gram74_left := by decide +kernel

private def box27758_11_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram74_run0 0 0 4 6 (-63111031128815) true).map Grid.toRows)
private def box27758_11_gram74_right : Option (Grid 12) := box27758_11_gram74_rightRows.map Grid.ofRows
private theorem box27758_11_gram74_right_eq : splitChild? row27758Orientation.signs box27758_11_gram74_run0 0 0 4 6 (-63111031128815) true = box27758_11_gram74_right := by decide +kernel

private def box27758_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram74_left.bind (run row27758Orientation.signs 2 0x65406094))).map Grid.toRows)
private def box27758_11_gram75_run0 : Option (Grid 12) := box27758_11_gram75_run0Rows.map Grid.ofRows
private theorem box27758_11_gram75_run0_eq : (box27758_11_gram74_left.bind (run row27758Orientation.signs 2 0x65406094)) = box27758_11_gram75_run0 := by decide +kernel

private theorem box27758_11_gram75_run : box27758_11_gram74_left.bind (run row27758Orientation.signs 2 0x65406094) = box27758_11_gram75_run0 :=
  box27758_11_gram75_run0_eq

private def box27758_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram75_run0 0 0 1 9 (121662527372743) false).map Grid.toRows)
private def box27758_11_gram75_left : Option (Grid 12) := box27758_11_gram75_leftRows.map Grid.ofRows
private theorem box27758_11_gram75_left_eq : splitChild? row27758Orientation.signs box27758_11_gram75_run0 0 0 1 9 (121662527372743) false = box27758_11_gram75_left := by decide +kernel

private def box27758_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram75_run0 0 0 1 9 (121662527372743) true).map Grid.toRows)
private def box27758_11_gram75_right : Option (Grid 12) := box27758_11_gram75_rightRows.map Grid.ofRows
private theorem box27758_11_gram75_right_eq : splitChild? row27758Orientation.signs box27758_11_gram75_run0 0 0 1 9 (121662527372743) true = box27758_11_gram75_right := by decide +kernel

private def box27758_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram75_left.bind (run row27758Orientation.signs 31 0x409660a5a085a084a062a061a8418490a4506540a165609485936593a0628091a061534140316540a495a165659463946194609481934391509195419031))).map Grid.toRows)
private def box27758_11_gram76_run0 : Option (Grid 12) := box27758_11_gram76_run0Rows.map Grid.ofRows
private theorem box27758_11_gram76_run0_eq : (box27758_11_gram75_left.bind (run row27758Orientation.signs 31 0x409660a5a085a084a062a061a8418490a4506540a165609485936593a0628091a061534140316540a495a165659463946194609481934391509195419031)) = box27758_11_gram76_run0 := by decide +kernel

private theorem box27758_11_gram76_run : box27758_11_gram75_left.bind (run row27758Orientation.signs 31 0x409660a5a085a084a062a061a8418490a4506540a165609485936593a0628091a061534140316540a495a165659463946194609481934391509195419031) = box27758_11_gram76_run0 :=
  box27758_11_gram76_run0_eq

def box27758_11_gram76 : Tree 12 := .close 31 0x409660a5a085a084a062a061a8418490a4506540a165609485936593a0628091a061534140316540a495a165659463946194609481934391509195419031
private theorem box27758_11_gram76_checked : box27758_11_gram76.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram75_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram76_run (by decide +kernel)

private def box27758_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram75_right.bind (run row27758Orientation.signs 28 0x60a5a085a084a062a061a841a4506540a165609485936593a0628091a061654153414031a495a16565946194819384914391509195419031))).map Grid.toRows)
private def box27758_11_gram77_run0 : Option (Grid 12) := box27758_11_gram77_run0Rows.map Grid.ofRows
private theorem box27758_11_gram77_run0_eq : (box27758_11_gram75_right.bind (run row27758Orientation.signs 28 0x60a5a085a084a062a061a841a4506540a165609485936593a0628091a061654153414031a495a16565946194819384914391509195419031)) = box27758_11_gram77_run0 := by decide +kernel

private theorem box27758_11_gram77_run : box27758_11_gram75_right.bind (run row27758Orientation.signs 28 0x60a5a085a084a062a061a841a4506540a165609485936593a0628091a061654153414031a495a16565946194819384914391509195419031) = box27758_11_gram77_run0 :=
  box27758_11_gram77_run0_eq

def box27758_11_gram77 : Tree 12 := .close 28 0x60a5a085a084a062a061a841a4506540a165609485936593a0628091a061654153414031a495a16565946194819384914391509195419031
private theorem box27758_11_gram77_checked : box27758_11_gram77.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram75_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram77_run (by decide +kernel)

def box27758_11_gram75 : Tree 12 := .split 2 0x65406094 1 9 (121662527372743) box27758_11_gram76 box27758_11_gram77
private theorem box27758_11_gram75_checked : box27758_11_gram75.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram74_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram75_run box27758_11_gram75_left_eq box27758_11_gram75_right_eq box27758_11_gram76_checked box27758_11_gram77_checked

private def box27758_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram74_right.bind (run row27758Orientation.signs 19 0xa840a0628091a061a495a1656540609461846593849390535341504140314396869463946194))).map Grid.toRows)
private def box27758_11_gram78_run0 : Option (Grid 12) := box27758_11_gram78_run0Rows.map Grid.ofRows
private theorem box27758_11_gram78_run0_eq : (box27758_11_gram74_right.bind (run row27758Orientation.signs 19 0xa840a0628091a061a495a1656540609461846593849390535341504140314396869463946194)) = box27758_11_gram78_run0 := by decide +kernel

private theorem box27758_11_gram78_run : box27758_11_gram74_right.bind (run row27758Orientation.signs 19 0xa840a0628091a061a495a1656540609461846593849390535341504140314396869463946194) = box27758_11_gram78_run0 :=
  box27758_11_gram78_run0_eq

private def box27758_11_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram78_run0 0 0 1 9 (121662527372743) false).map Grid.toRows)
private def box27758_11_gram78_left : Option (Grid 12) := box27758_11_gram78_leftRows.map Grid.ofRows
private theorem box27758_11_gram78_left_eq : splitChild? row27758Orientation.signs box27758_11_gram78_run0 0 0 1 9 (121662527372743) false = box27758_11_gram78_left := by decide +kernel

private def box27758_11_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram78_run0 0 0 1 9 (121662527372743) true).map Grid.toRows)
private def box27758_11_gram78_right : Option (Grid 12) := box27758_11_gram78_rightRows.map Grid.ofRows
private theorem box27758_11_gram78_right_eq : splitChild? row27758Orientation.signs box27758_11_gram78_run0 0 0 1 9 (121662527372743) true = box27758_11_gram78_right := by decide +kernel

private def box27758_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram78_left.bind (run row27758Orientation.signs 24 0xa085a0656094a084a06485936593a84153414031a450654085a6a096a986869463948493605343918091509195419031))).map Grid.toRows)
private def box27758_11_gram79_run0 : Option (Grid 12) := box27758_11_gram79_run0Rows.map Grid.ofRows
private theorem box27758_11_gram79_run0_eq : (box27758_11_gram78_left.bind (run row27758Orientation.signs 24 0xa085a0656094a084a06485936593a84153414031a450654085a6a096a986869463948493605343918091509195419031)) = box27758_11_gram79_run0 := by decide +kernel

private theorem box27758_11_gram79_run : box27758_11_gram78_left.bind (run row27758Orientation.signs 24 0xa085a0656094a084a06485936593a84153414031a450654085a6a096a986869463948493605343918091509195419031) = box27758_11_gram79_run0 :=
  box27758_11_gram79_run0_eq

def box27758_11_gram79 : Tree 12 := .close 24 0xa085a0656094a084a06485936593a84153414031a450654085a6a096a986869463948493605343918091509195419031
private theorem box27758_11_gram79_checked : box27758_11_gram79.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram78_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram79_run (by decide +kernel)

private def box27758_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram78_right.bind (run row27758Orientation.signs 8 0x5431539885a686948593849343919541))).map Grid.toRows)
private def box27758_11_gram80_run0 : Option (Grid 12) := box27758_11_gram80_run0Rows.map Grid.ofRows
private theorem box27758_11_gram80_run0_eq : (box27758_11_gram78_right.bind (run row27758Orientation.signs 8 0x5431539885a686948593849343919541)) = box27758_11_gram80_run0 := by decide +kernel

private theorem box27758_11_gram80_run : box27758_11_gram78_right.bind (run row27758Orientation.signs 8 0x5431539885a686948593849343919541) = box27758_11_gram80_run0 :=
  box27758_11_gram80_run0_eq

def box27758_11_gram80 : Tree 12 := .close 8 0x5431539885a686948593849343919541
private theorem box27758_11_gram80_checked : box27758_11_gram80.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram78_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram80_run (by decide +kernel)

def box27758_11_gram78 : Tree 12 := .split 19 0xa840a0628091a061a495a1656540609461846593849390535341504140314396869463946194 1 9 (121662527372743) box27758_11_gram79 box27758_11_gram80
private theorem box27758_11_gram78_checked : box27758_11_gram78.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram74_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram78_run box27758_11_gram78_left_eq box27758_11_gram78_right_eq box27758_11_gram79_checked box27758_11_gram80_checked

def box27758_11_gram74 : Tree 12 := .split 6 0x403181934391509195419031 4 6 (-63111031128815) box27758_11_gram75 box27758_11_gram78
private theorem box27758_11_gram74_checked : box27758_11_gram74.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram66_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram74_run box27758_11_gram74_left_eq box27758_11_gram74_right_eq box27758_11_gram75_checked box27758_11_gram78_checked

def box27758_11_gram66 : Tree 12 := .split 0 0x0 1 9 (112044906633969) box27758_11_gram67 box27758_11_gram74
private theorem box27758_11_gram66_checked : box27758_11_gram66.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram65_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram66_run box27758_11_gram66_left_eq box27758_11_gram66_right_eq box27758_11_gram67_checked box27758_11_gram74_checked

private def box27758_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram65_right.bind (run row27758Orientation.signs 3 0x329086949264))).map Grid.toRows)
private def box27758_11_gram81_run0 : Option (Grid 12) := box27758_11_gram81_run0Rows.map Grid.ofRows
private theorem box27758_11_gram81_run0_eq : (box27758_11_gram65_right.bind (run row27758Orientation.signs 3 0x329086949264)) = box27758_11_gram81_run0 := by decide +kernel

private theorem box27758_11_gram81_run : box27758_11_gram65_right.bind (run row27758Orientation.signs 3 0x329086949264) = box27758_11_gram81_run0 :=
  box27758_11_gram81_run0_eq

private def box27758_11_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram81_run0 0 0 1 9 (112044906633969) false).map Grid.toRows)
private def box27758_11_gram81_left : Option (Grid 12) := box27758_11_gram81_leftRows.map Grid.ofRows
private theorem box27758_11_gram81_left_eq : splitChild? row27758Orientation.signs box27758_11_gram81_run0 0 0 1 9 (112044906633969) false = box27758_11_gram81_left := by decide +kernel

private def box27758_11_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram81_run0 0 0 1 9 (112044906633969) true).map Grid.toRows)
private def box27758_11_gram81_right : Option (Grid 12) := box27758_11_gram81_rightRows.map Grid.ofRows
private theorem box27758_11_gram81_right_eq : splitChild? row27758Orientation.signs box27758_11_gram81_run0 0 0 1 9 (112044906633969) true = box27758_11_gram81_right := by decide +kernel

private def box27758_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram81_left.bind (run row27758Orientation.signs 31 0xa950325082964296a061a165526392539053a0629250325095406540521052a6905360539540654021306094659390535341403161986184819343915091))).map Grid.toRows)
private def box27758_11_gram82_run0 : Option (Grid 12) := box27758_11_gram82_run0Rows.map Grid.ofRows
private theorem box27758_11_gram82_run0_eq : (box27758_11_gram81_left.bind (run row27758Orientation.signs 31 0xa950325082964296a061a165526392539053a0629250325095406540521052a6905360539540654021306094659390535341403161986184819343915091)) = box27758_11_gram82_run0 := by decide +kernel

private theorem box27758_11_gram82_run : box27758_11_gram81_left.bind (run row27758Orientation.signs 31 0xa950325082964296a061a165526392539053a0629250325095406540521052a6905360539540654021306094659390535341403161986184819343915091) = box27758_11_gram82_run0 :=
  box27758_11_gram82_run0_eq

private def box27758_11_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram82_run0 0 0 4 6 (-40786402991447) false).map Grid.toRows)
private def box27758_11_gram82_left : Option (Grid 12) := box27758_11_gram82_leftRows.map Grid.ofRows
private theorem box27758_11_gram82_left_eq : splitChild? row27758Orientation.signs box27758_11_gram82_run0 0 0 4 6 (-40786402991447) false = box27758_11_gram82_left := by decide +kernel

private def box27758_11_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram82_run0 0 0 4 6 (-40786402991447) true).map Grid.toRows)
private def box27758_11_gram82_right : Option (Grid 12) := box27758_11_gram82_rightRows.map Grid.ofRows
private theorem box27758_11_gram82_right_eq : splitChild? row27758Orientation.signs box27758_11_gram82_run0 0 0 4 6 (-40786402991447) true = box27758_11_gram82_right := by decide +kernel

private def box27758_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram82_left.bind (run row27758Orientation.signs 15 0xa8212130a29682969253a950325052a6a1656593a061a165869463946194))).map Grid.toRows)
private def box27758_11_gram83_run0 : Option (Grid 12) := box27758_11_gram83_run0Rows.map Grid.ofRows
private theorem box27758_11_gram83_run0_eq : (box27758_11_gram82_left.bind (run row27758Orientation.signs 15 0xa8212130a29682969253a950325052a6a1656593a061a165869463946194)) = box27758_11_gram83_run0 := by decide +kernel

private theorem box27758_11_gram83_run : box27758_11_gram82_left.bind (run row27758Orientation.signs 15 0xa8212130a29682969253a950325052a6a1656593a061a165869463946194) = box27758_11_gram83_run0 :=
  box27758_11_gram83_run0_eq

private def box27758_11_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram83_run0 0 0 1 9 (102427285895195) false).map Grid.toRows)
private def box27758_11_gram83_left : Option (Grid 12) := box27758_11_gram83_leftRows.map Grid.ofRows
private theorem box27758_11_gram83_left_eq : splitChild? row27758Orientation.signs box27758_11_gram83_run0 0 0 1 9 (102427285895195) false = box27758_11_gram83_left := by decide +kernel

private def box27758_11_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_11_gram83_run0 0 0 1 9 (102427285895195) true).map Grid.toRows)
private def box27758_11_gram83_right : Option (Grid 12) := box27758_11_gram83_rightRows.map Grid.ofRows
private theorem box27758_11_gram83_right_eq : splitChild? row27758Orientation.signs box27758_11_gram83_run0 0 0 1 9 (102427285895195) true = box27758_11_gram83_right := by decide +kernel

private def box27758_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram83_left.bind (run row27758Orientation.signs 32 0xa530a32050a9a398a098a896a986a095a06586946094a06465939053849180915091a84153414031a950a4506540a986a495869463946094a06484938193905360538491539143915091409195419031))).map Grid.toRows)
private def box27758_11_gram84_run0 : Option (Grid 12) := box27758_11_gram84_run0Rows.map Grid.ofRows
private theorem box27758_11_gram84_run0_eq : (box27758_11_gram83_left.bind (run row27758Orientation.signs 32 0xa530a32050a9a398a098a896a986a095a06586946094a06465939053849180915091a84153414031a950a4506540a986a495869463946094a06484938193905360538491539143915091409195419031)) = box27758_11_gram84_run0 := by decide +kernel

private def box27758_11_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram84_run0.bind (run row27758Orientation.signs 8 0xa530a32050a9a398a098a896a986a095))).map Grid.toRows)
private def box27758_11_gram84_run32 : Option (Grid 12) := box27758_11_gram84_run32Rows.map Grid.ofRows
private theorem box27758_11_gram84_run32_eq : (box27758_11_gram84_run0.bind (run row27758Orientation.signs 8 0xa530a32050a9a398a098a896a986a095)) = box27758_11_gram84_run32 := by decide +kernel

private theorem box27758_11_gram84_run : box27758_11_gram83_left.bind (run row27758Orientation.signs 40 0xa530a32050a9a398a098a896a986a095a06586946094a06465939053849180915091a84153414031a950a4506540a986a495869463946094a06484938193905360538491539143915091409195419031) = box27758_11_gram84_run32 :=
  run_from_eq row27758Orientation.signs 32 8 0xa530a32050a9a398a098a896a986a095a06586946094a06465939053849180915091a84153414031a950a4506540a986a495869463946094a06484938193905360538491539143915091409195419031 box27758_11_gram84_run0_eq (box27758_11_gram84_run32_eq)

def box27758_11_gram84 : Tree 12 := .close 40 0xa530a32050a9a398a098a896a986a095a06586946094a06465939053849180915091a84153414031a950a4506540a986a495869463946094a06484938193905360538491539143915091409195419031
private theorem box27758_11_gram84_checked : box27758_11_gram84.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram83_left = true :=
  Tree.checkToFrom_close_eq box27758_11_gram84_run (by decide +kernel)

private def box27758_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram83_right.bind (run row27758Orientation.signs 11 0x5431539885a6a8968694859365938493539143919541))).map Grid.toRows)
private def box27758_11_gram85_run0 : Option (Grid 12) := box27758_11_gram85_run0Rows.map Grid.ofRows
private theorem box27758_11_gram85_run0_eq : (box27758_11_gram83_right.bind (run row27758Orientation.signs 11 0x5431539885a6a8968694859365938493539143919541)) = box27758_11_gram85_run0 := by decide +kernel

private theorem box27758_11_gram85_run : box27758_11_gram83_right.bind (run row27758Orientation.signs 11 0x5431539885a6a8968694859365938493539143919541) = box27758_11_gram85_run0 :=
  box27758_11_gram85_run0_eq

def box27758_11_gram85 : Tree 12 := .close 11 0x5431539885a6a8968694859365938493539143919541
private theorem box27758_11_gram85_checked : box27758_11_gram85.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram83_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram85_run (by decide +kernel)

def box27758_11_gram83 : Tree 12 := .split 15 0xa8212130a29682969253a950325052a6a1656593a061a165869463946194 1 9 (102427285895195) box27758_11_gram84 box27758_11_gram85
private theorem box27758_11_gram83_checked : box27758_11_gram83.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram82_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram83_run box27758_11_gram83_left_eq box27758_11_gram83_right_eq box27758_11_gram84_checked box27758_11_gram85_checked

private def box27758_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram82_right.bind (run row27758Orientation.signs 31 0x21a6a285a185a1656184859365938493a1825281a26184515341a821216085a652a6a8964396a2968296a165869463946194609461849264428165402130))).map Grid.toRows)
private def box27758_11_gram86_run0 : Option (Grid 12) := box27758_11_gram86_run0Rows.map Grid.ofRows
private theorem box27758_11_gram86_run0_eq : (box27758_11_gram82_right.bind (run row27758Orientation.signs 31 0x21a6a285a185a1656184859365938493a1825281a26184515341a821216085a652a6a8964396a2968296a165869463946194609461849264428165402130)) = box27758_11_gram86_run0 := by decide +kernel

private theorem box27758_11_gram86_run : box27758_11_gram82_right.bind (run row27758Orientation.signs 31 0x21a6a285a185a1656184859365938493a1825281a26184515341a821216085a652a6a8964396a2968296a165869463946194609461849264428165402130) = box27758_11_gram86_run0 :=
  box27758_11_gram86_run0_eq

def box27758_11_gram86 : Tree 12 := .close 31 0x21a6a285a185a1656184859365938493a1825281a26184515341a821216085a652a6a8964396a2968296a165869463946194609461849264428165402130
private theorem box27758_11_gram86_checked : box27758_11_gram86.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram82_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram86_run (by decide +kernel)

def box27758_11_gram82 : Tree 12 := .split 31 0xa950325082964296a061a165526392539053a0629250325095406540521052a6905360539540654021306094659390535341403161986184819343915091 4 6 (-40786402991447) box27758_11_gram83 box27758_11_gram86
private theorem box27758_11_gram82_checked : box27758_11_gram82.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram81_left = true :=
  Tree.checkToFrom_split_eq box27758_11_gram82_run box27758_11_gram82_left_eq box27758_11_gram82_right_eq box27758_11_gram83_checked box27758_11_gram86_checked

private def box27758_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_11_gram81_right.bind (run row27758Orientation.signs 18 0x85a6a8968694859365938493954065404396639460949053534150414031439643915091))).map Grid.toRows)
private def box27758_11_gram87_run0 : Option (Grid 12) := box27758_11_gram87_run0Rows.map Grid.ofRows
private theorem box27758_11_gram87_run0_eq : (box27758_11_gram81_right.bind (run row27758Orientation.signs 18 0x85a6a8968694859365938493954065404396639460949053534150414031439643915091)) = box27758_11_gram87_run0 := by decide +kernel

private theorem box27758_11_gram87_run : box27758_11_gram81_right.bind (run row27758Orientation.signs 18 0x85a6a8968694859365938493954065404396639460949053534150414031439643915091) = box27758_11_gram87_run0 :=
  box27758_11_gram87_run0_eq

def box27758_11_gram87 : Tree 12 := .close 18 0x85a6a8968694859365938493954065404396639460949053534150414031439643915091
private theorem box27758_11_gram87_checked : box27758_11_gram87.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram81_right = true :=
  Tree.checkToFrom_close_eq box27758_11_gram87_run (by decide +kernel)

def box27758_11_gram81 : Tree 12 := .split 3 0x329086949264 1 9 (112044906633969) box27758_11_gram82 box27758_11_gram87
private theorem box27758_11_gram81_checked : box27758_11_gram81.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram65_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram81_run box27758_11_gram81_left_eq box27758_11_gram81_right_eq box27758_11_gram82_checked box27758_11_gram87_checked

def box27758_11_gram65 : Tree 12 := .split 1 0x6194 4 6 (-51948717060131) box27758_11_gram66 box27758_11_gram81
private theorem box27758_11_gram65_checked : box27758_11_gram65.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram55_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram65_run box27758_11_gram65_left_eq box27758_11_gram65_right_eq box27758_11_gram66_checked box27758_11_gram81_checked

def box27758_11_gram55 : Tree 12 := .split 0 0x0 1 9 (92809665156422) box27758_11_gram56 box27758_11_gram65
theorem box27758_11_gram55_checked : box27758_11_gram55.checkToFrom row27758Orientation.signs (fun _ => false) box27758_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box27758_11_gram55_run box27758_11_gram55_left_eq box27758_11_gram55_right_eq box27758_11_gram56_checked box27758_11_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
